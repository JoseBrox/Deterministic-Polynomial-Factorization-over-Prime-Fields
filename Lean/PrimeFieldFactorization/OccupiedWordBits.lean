import PrimeFieldFactorization.SignedFixedContribution

namespace PrimeFieldTapeLedger.ReducedAddTape

/-! The original generic zipper and word-pair codec, extracted without
semantic changes from MountedToomContinuationBits and MountedToomFrameBits.
Moving these declarations to the common Core dependency avoids a second tape model. -/

/-- Zipper for a standard two-way bit tape, blank bit `false`.
The two lists are physical half-tapes, not finite-control fields. -/
structure ContinuationBitTape where
  left : List Bool
  current : Bool
  right : List Bool

inductive ContinuationBitMove where
  | left
  | stay
  | right

/-- One write at the scanned cell and one head step per tape. -/
def continuationBitStep (t : ContinuationBitTape) (write : Bool) :
    ContinuationBitMove → ContinuationBitTape
  | .left => ⟨t.left.tail,t.left.headD false,write::t.right⟩
  | .stay => ⟨t.left,write,t.right⟩
  | .right => ⟨write::t.left,t.right.headD false,t.right.tail⟩

/-- Two physical bit tapes per word: occupied and digit. In
particular an occupied zero is not the blank end of the word. -/
def wordBitCode (b lane : Bool) : Bool := if lane then b else true

def bitZeroTail (xs : List Bool) : Prop := ∀ b ∈ xs, b = false

theorem bitZeroTail_nil : bitZeroTail [] := fun _ h => False.elim (List.not_mem_nil h)

theorem bitZeroTail_cons {a : Bool} {as : List Bool} (ha : a = false) (hs : bitZeroTail as) :
    bitZeroTail (a::as) := fun b h => (List.mem_cons.mp h).elim (fun E => E.trans ha) (hs b)

theorem bitZeroTail_head {as : List Bool} (h : bitZeroTail as) : as.headD false = false := by
  cases as with
  | nil => rfl
  | cons a as => exact h a (by simp)

theorem bitZeroTail_tail {as : List Bool} (h : bitZeroTail as) : bitZeroTail as.tail := by
  cases as with
  | nil => exact bitZeroTail_nil
  | cons a as => exact fun b h' => h b (List.mem_cons_of_mem _ h')

def wordBitRead : List Bool → Bool → Bool
  | [],_ => false
  | x::_,j => wordBitCode x j

/-- Occupied left/right cells are physical bit pairs; far blank
padding is ignored. The read equation fixes the actual cursor. -/
structure WordBitView (t : Bool → ContinuationBitTape) (w : WordHead) : Prop where
  left : ∀ i, ∃ p, (t i).left = w.past.map (fun b => wordBitCode b i)++p ∧ bitZeroTail p
  current : ∀ i, (t i).current = wordBitRead w.rest i
  right : ∀ i, ∃ p, (t i).right = w.rest.tail.map (fun b => wordBitCode b i)++p ∧ bitZeroTail p

def wordBitMount (w : WordHead) : Bool → ContinuationBitTape := fun i =>
  ⟨w.past.map (fun b => wordBitCode b i),wordBitRead w.rest i,w.rest.tail.map (fun b => wordBitCode b i)⟩

theorem wordBitMount_view (w : WordHead) : WordBitView (wordBitMount w) w :=
  ⟨fun _ => ⟨[],by simp [wordBitMount],bitZeroTail_nil⟩,fun _ => rfl,
    fun _ => ⟨[],by simp [wordBitMount],bitZeroTail_nil⟩⟩

/-- Simultaneous one-cell transport of the two bit readers. A
supplied pair writes that pair at the old coordinate before moving. -/
def wordBitMove (t : Bool → ContinuationBitTape) (write : Bool → Bool)
    (direction : ContinuationBitMove) : Bool → ContinuationBitTape :=
  fun i => continuationBitStep (t i) (write i) direction

def wordBitKeep (t : Bool → ContinuationBitTape) (direction : ContinuationBitMove) :=
  wordBitMove t (fun i => (t i).current) direction

theorem wordBitView_writeRight (t : Bool → ContinuationBitTape) (w : WordHead) (b : Bool)
    (H : WordBitView t w) :
    WordBitView (wordBitMove t (wordBitCode b) .right) ⟨b::w.past,w.rest.tail⟩ := by
  refine ⟨?_,?_,?_⟩
  · intro j
    obtain ⟨p,L,P⟩ := H.left j
    exact ⟨p,by simp only [wordBitMove,continuationBitStep,L,List.map_cons,List.cons_append],P⟩
  · intro j
    obtain ⟨p,R,P⟩ := H.right j
    change (t j).right.headD false = wordBitRead w.rest.tail j
    rw [R]
    cases w.rest.tail with
    | nil => exact bitZeroTail_head P
    | cons a as => rfl
  · intro j
    obtain ⟨p,R,P⟩ := H.right j
    change ∃ r, (t j).right.tail = w.rest.tail.tail.map (fun b => wordBitCode b j)++r ∧ bitZeroTail r
    rw [R]
    cases w.rest.tail with
    | nil => exact ⟨p.tail,rfl,bitZeroTail_tail P⟩
    | cons a as => exact ⟨p,rfl,P⟩

theorem wordBitView_gather (t : Bool → ContinuationBitTape) (p rs : List Bool) (b : Bool)
    (H : WordBitView t ⟨p,b::rs⟩) :
    WordBitView (wordBitKeep t .right) ⟨b::p,rs⟩ := by
  have E : (fun i => (t i).current) = wordBitCode b :=
    funext H.current
  unfold wordBitKeep
  rw [E]
  exact wordBitView_writeRight t ⟨p,b::rs⟩ b H

theorem wordBitView_moveLeft (t : Bool → ContinuationBitTape) (p rs : List Bool) (b : Bool)
    (H : WordBitView t ⟨b::p,rs⟩) :
    WordBitView (wordBitKeep t .left) ⟨p,b::rs⟩ := by
  refine ⟨?_,?_,?_⟩
  · intro j
    obtain ⟨r,R,P⟩ := H.left j
    exact ⟨r,by simp only [wordBitKeep,wordBitMove,continuationBitStep,R,List.map_cons,List.cons_append,List.tail_cons],P⟩
  · intro j
    obtain ⟨r,R,_⟩ := H.left j
    simp only [wordBitKeep,wordBitMove,continuationBitStep,R,List.map_cons,List.cons_append,List.headD_cons,wordBitRead]
  · intro j
    obtain ⟨r,R,P⟩ := H.right j
    change ∃ z, (t j).current::(t j).right = rs.map (fun i => wordBitCode i j)++z ∧ bitZeroTail z
    cases rs with
    | nil => exact ⟨(t j).current::r,by simpa only [List.tail_nil,List.map_nil,List.nil_append] using congrArg (List.cons (t j).current) R,
        bitZeroTail_cons (H.current j) P⟩
    | cons a as =>
      exact ⟨r,by simp only [H.current j,wordBitRead,R,List.tail_cons,List.map_cons,List.cons_append],P⟩

/-- Erasing a word's last remaining scanned cell needs no
unaccounted shift of a live right suffix. -/
theorem wordBitView_eraseEnd (t : Bool → ContinuationBitTape) (past : List Bool) (b : Bool)
    (H : WordBitView t ⟨past,[b]⟩) :
    WordBitView (wordBitMove t (fun _ => false) .stay) ⟨past,[]⟩ :=
  ⟨H.left,fun _ => rfl,H.right⟩

theorem wordBitView_probeEmpty (t : Bool → ContinuationBitTape) (rest : List Bool)
    (H : WordBitView t ⟨[],rest⟩) :
    (fun j => (wordBitKeep t .left j).current) = fun _ => false := by
  funext j
  obtain ⟨p,R,P⟩ := H.left j
  have L : (t j).left = p := by simpa only [List.map_nil,List.nil_append] using R
  change (t j).left.headD false = false
  rw [L]
  exact bitZeroTail_head P

/-- A left-end test physically backs out of the blank cell; the
cursor and all live cells stay the same modulo blank padding. -/
theorem wordBitView_restoreEmpty (t : Bool → ContinuationBitTape) (rest : List Bool)
    (H : WordBitView t ⟨[],rest⟩) :
    WordBitView (wordBitKeep (wordBitKeep t .left) .right) ⟨[],rest⟩ := by
  refine ⟨?_,H.current,H.right⟩
  intro j
  obtain ⟨p,R,P⟩ := H.left j
  have L : (t j).left = p := by simpa only [List.map_nil,List.nil_append] using R
  refine ⟨p.headD false::p.tail,?_,bitZeroTail_cons (bitZeroTail_head P) (bitZeroTail_tail P)⟩
  change (t j).left.headD false::(t j).left.tail = _
  rw [L]
  rfl

end PrimeFieldTapeLedger.ReducedAddTape
