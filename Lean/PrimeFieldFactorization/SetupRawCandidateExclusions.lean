import PrimeFieldFactorization.SetupRawCandidateLower

namespace PrimeFieldSetupLedger.RawCandidateExclusions
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open ConductorGateTape (Job)

inductive Mark where | word | stop
abbrev Input := WordFrameCell Mark
abbrev PairCell := ConductorGateTape.Exclusion.Cell
abbrev Exclusion := ConductorGateTape.Exclusion.State

structure InputHead where
  past : List Input
  rest : List Input

structure Saved where
  candidate : RawCandidateLower.Cursor
  later : List Job

inductive Resume where
  | once
  | direct (old : Saved)
  | avoid (old : Saved) (direct : Exclusion)

inductive State where
  | entry (mounted : RawCandidateLower.State) (comparisons : InputHead)
  | boundary (q : WordHead) (c : InputHead) (written : List PairCell) (resume : Resume)
  | scan (q : WordHead) (c : InputHead) (written : List PairCell) (resume : Resume)
  | port (q : WordHead) (c : InputHead) (written : List PairCell) (resume : Resume)
  | backCandidate (q : WordHead) (c : InputHead) (written : List PairCell) (resume : Resume)
  | backOutput (q : WordHead) (c : InputHead) (written read : List PairCell) (resume : Resume)
  | complete (q : WordHead) (c : InputHead) (mounted : Exclusion) (resume : Resume)
  | paired (restored : ConductorGateTape.State) (candidate : RawCandidateLower.Cursor) (c : InputHead)
      (direct avoid : Job)
  | malformed (q : WordHead) (c : InputHead) (written : List PairCell) (resume : Resume)
  | refused (old : RawCandidateLower.State) (c : InputHead)

private def pairBit (x y : Bool) : PairCell := .pair ⟨x,y,false⟩

/-- At entry the original lower operand is moved, not copied. Each
pair reads one live candidate cell and one literal comparison cell;
the former is rewound at every word delimiter. An independent
output head writes the pairs, separators and stop on a blank tape,
then rewinds. Direct and avoid use the same controller and q head.
Neither circuit is invoked while these two operands are produced. -/
def tick : State → State × List Bool
  | .entry old c =>
    match old with
    | .gate (.running (.lower ⟨.low,[],bs⟩) later []) src =>
      (.boundary ⟨[],bs⟩ c [] (.direct ⟨src,later⟩),[])
    | _ => (.refused old c,[])
  | .boundary q c dst k =>
    match c.rest with
    | .frame .stop::rs => (.backOutput q ⟨.frame .stop::c.past,rs⟩ (.stop::dst) [] k,[])
    | .data _::_ | .port::_ => (.scan q c dst k,[])
    | _ => (.malformed q c dst k,[])
  | .scan q c dst k =>
    match q.rest,c.rest with
    | x::xs,.data b::rs => (.scan (q.advance x xs) ⟨.data b::c.past,rs⟩ (pairBit x b::dst) k,[])
    | [],.port::rs => (.port q ⟨.port::c.past,rs⟩ dst k,[])
    | _,_ => (.malformed q c dst k,[])
  | .port q c dst k =>
    match c.rest with
    | .frame .word::rs =>
      (.backCandidate q ⟨.frame .word::c.past,rs⟩ (.separator::dst) k,[])
    | _ => (.malformed q c dst k,[])
  | .backCandidate q c dst k =>
    match q.past with
    | x::xs => (.backCandidate ⟨xs,x::q.rest⟩ c dst k,[])
    | [] => (.boundary q c dst k,[])
  | .backOutput q c dst rd k =>
    match dst with
    | a::as => (.backOutput q c as (a::rd) k,[])
    | [] => (.complete q c ⟨.boundary,[],rd⟩ k,[])
  | s@(.complete q c mounted k) =>
    match k with
    | .once => (s,[])
    | .direct old => (.boundary q c [] (.avoid old mounted),[])
    | .avoid old dir =>
      (.paired (.running (.lower ⟨.low,q.past,q.rest⟩) old.later []) old.candidate c
        (.exclude true dir) (.exclude false mounted),[])
  | s@(.paired _ _ _ _ _) | s@(.malformed _ _ _ _) | s@(.refused _ _) => (s,[])

/-- Continuation-tagged single-slot word frames; the separate block
terminator is a tag at a word boundary. -/
def word (bs : List Bool) : List Input := bs.map .data++[.port,.frame .word]

def words : List (List Bool) → List Input
  | [] => []
  | bs::rest => word bs++words rest

def block (ws : List (List Bool)) : List Input := words ws++[.frame .stop]

def pairs : List Bool → List Bool → List PairCell
  | a::as,b::bs => pairBit a b::pairs as bs
  | _,_ => []

def layout (q : List Bool) : List (List Bool) → List PairCell
  | [] => []
  | bs::rest => pairs q bs++ .separator::layout q rest

def mounted (q : List Bool) (ws : List (List Bool)) : Exclusion :=
  ⟨.boundary,[],layout q ws++[.stop]⟩

private theorem read_pairs (xs bs back : List Bool) (past rest : List Input) (dst : List PairCell)
    (k : Resume) (len : bs.length=xs.length) :
    execute tick xs.length (.scan ⟨back,xs⟩ ⟨past,bs.map .data++rest⟩ dst k) =
        (.scan ⟨xs.reverse++back,[]⟩ ⟨bs.reverse.map .data++past,rest⟩
          ((pairs xs bs).reverse++dst) k,[]) := by
  induction xs generalizing bs past back dst with
  | nil =>
    cases bs with
    | nil => rfl
    | cons => simp at len
  | cons x xs ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have Go : tick (.scan ⟨back,x::xs⟩ ⟨past,(b::bs).map .data++rest⟩ dst k) =
        (.scan ⟨x::back,xs⟩ ⟨.data b::past,bs.map .data++rest⟩ (pairBit x b::dst) k,[]) := rfl
      rw [List.length_cons,execute.eq_2,Go]
      simp only [ih _ _ _ _ (by simpa using len),List.nil_append]
      simp [pairs,List.reverse_cons,List.append_assoc]

private theorem candidate_back (left right : List Bool) (c : InputHead) (dst : List PairCell)
    (k : Resume) :
    execute tick (left.length+1) (.backCandidate ⟨left,right⟩ c dst k) =
        (.boundary ⟨[],left.reverse++right⟩ c dst k,[]) := by
  induction left generalizing right with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [tick,ih,List.nil_append,List.reverse_cons,List.append_assoc,List.cons_append]

private theorem one_word (q bs : List Bool) (past rest : List Input) (dst : List PairCell)
    (k : Resume) (len : bs.length=q.length) :
    execute tick (2*q.length+4) (.boundary ⟨[],q⟩ ⟨past,word bs++rest⟩ dst k) =
        (.boundary ⟨[],q⟩ ⟨(word bs).reverse++past,rest⟩
          (.separator::((pairs q bs).reverse++dst)) k,[]) := by
  let c : InputHead := ⟨past,bs.map .data++ .port::.frame .word::rest⟩
  let middle : State := .scan ⟨[],q⟩ c dst k
  let cut : InputHead := ⟨bs.reverse.map .data++past,.port::.frame .word::rest⟩
  let last : InputHead := ⟨.frame .word::.port::(bs.reverse.map .data++past),rest⟩
  let out := (pairs q bs).reverse++dst
  have Go : tick (.boundary ⟨[],q⟩ ⟨past,word bs++rest⟩ dst k)=(middle,[]) := by
    cases bs <;> simp [word,middle,c,tick,List.append_assoc]
  have R : execute tick q.length middle=(.scan ⟨q.reverse,[]⟩ cut out k,[]) := by
    simpa only [middle,c,cut,out,List.append_nil] using
      read_pairs q bs [] past (.port::.frame .word::rest) dst k len
  have S : execute tick 2 (.scan ⟨q.reverse,[]⟩ cut out k) =
      (.backCandidate ⟨q.reverse,[]⟩ last (.separator::out) k,[]) := rfl
  have U : execute tick (q.length+1) (.backCandidate ⟨q.reverse,[]⟩ last (.separator::out) k) =
      (.boundary ⟨[],q⟩ last (.separator::out) k,[]) := by
    simpa only [List.length_reverse,List.reverse_reverse,List.append_nil] using
      candidate_back q.reverse [] last (.separator::out) k
  rw [show 2*q.length+4=(q.length+2+(q.length+1))+1 by omega,execute.eq_2,Go]
  change execute tick (q.length+2+(q.length+1)) middle = _
  rw [execute_add,execute_add]
  simp only [R,S,U,List.nil_append]
  simp [last,out,word,List.reverse_append,List.map_reverse]

private theorem all_words (q : List Bool) (ws : List (List Bool)) (past rest : List Input)
    (dst : List PairCell) (k : Resume) (len : ∀ b ∈ ws, b.length=q.length) :
    execute tick ((2*q.length+4)*ws.length) (.boundary ⟨[],q⟩ ⟨past,words ws++rest⟩ dst k) =
      (.boundary ⟨[],q⟩ ⟨(words ws).reverse++past,rest⟩ ((layout q ws).reverse++dst) k,[]) := by
  induction ws generalizing past dst with
  | nil => rfl
  | cons b ws ih =>
    have H := one_word q b past (words ws++rest) dst k (len b (by simp))
    have L : ∀ a ∈ ws, a.length=q.length := fun a ha => len a (by simp [ha])
    have J := ih ((word b).reverse++past) (.separator::((pairs q b).reverse++dst)) L
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm ((2*q.length+4)*ws.length),execute_add]
    simp only [words,List.append_assoc,H,J,List.nil_append,layout,List.reverse_append,
      List.reverse_cons,List.cons_append]

private theorem output_back (q : WordHead) (c : InputHead) (dst rd : List PairCell) (k : Resume) :
    execute tick (dst.length+1) (.backOutput q c dst rd k) =
      (.complete q c ⟨.boundary,[],dst.reverse++rd⟩ k,[]) := by
  induction dst generalizing rd with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [tick,ih,List.nil_append,List.reverse_cons,List.append_assoc,List.cons_append]

private theorem pairs_size (q b : List Bool) (h : b.length=q.length) :
    (pairs q b).length=q.length := by
  induction q generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons z zs =>
      simp only [pairs,List.length_cons,ih zs (by simpa using h)]

private theorem layout_size (q : List Bool) (ws : List (List Bool))
    (h : ∀ b ∈ ws, b.length=q.length) :
    (layout q ws).length=(q.length+1)*ws.length := by
  induction ws with
  | nil => rfl
  | cons b ws ih =>
    simp only [layout,List.length_append,List.length_cons,
      pairs_size q b (h b (by simp)),ih (fun a ha => h a (by simp [ha])),Nat.mul_succ]
    omega

def cost (w k : Nat) := (3*w+5)*k+3

/-- The same proof mounts an arbitrary finite block, including an
empty one. No comparison bit has been produced; only the existing
paired-cell input has been authored and physically rewound. -/
theorem mount_block (q : List Bool) (ws : List (List Bool)) (past rest : List Input) (k : Resume)
    (len : ∀ b ∈ ws, b.length=q.length) :
    execute tick (cost q.length ws.length) (.boundary ⟨[],q⟩ ⟨past,block ws++rest⟩ [] k) =
      (.complete ⟨[],q⟩ ⟨(block ws).reverse++past,rest⟩ (mounted q ws) k,[]) := by
  let c : InputHead := ⟨.frame .stop::((words ws).reverse++past),rest⟩
  let zs := ConductorGateTape.Exclusion.Cell.stop::(layout q ws).reverse
  have P := all_words q ws past (.frame .stop::rest) [] k len
  simp only [List.append_nil] at P
  have Q : tick (.boundary ⟨[],q⟩ ⟨(words ws).reverse++past,.frame .stop::rest⟩ (layout q ws).reverse k) =
    (.backOutput ⟨[],q⟩ c zs [] k,[]) := rfl
  have R : execute tick (zs.length+1) (.backOutput ⟨[],q⟩ c zs [] k) =
      (.complete ⟨[],q⟩ c (mounted q ws) k,[]) := by
    simpa [zs,mounted,List.reverse_cons] using output_back ⟨[],q⟩ c zs [] k
  have W : cost q.length ws.length = (2*q.length+4)*ws.length+(zs.length+1+1) := by
    simp only [zs,List.length_cons,List.length_reverse,layout_size q ws len,cost]
    rw [show 3*q.length+5=(2*q.length+4)+(q.length+1) by omega,Nat.add_mul]
    omega
  have B : block ws++rest=words ws++ .frame .stop::rest := by simp [block,List.append_assoc]
  rw [W,B,execute_add,P]
  change execute tick (zs.length+1+1) _ = _
  rw [execute.eq_2,Q]
  simp only [R,List.nil_append,c,block,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append]

/-- The actual old lower state surrenders its current word, then the
same block loader fills two separate job inputs and gives the lower
word back at its original anchor. No second candidate read, no
comparison result, and no movement of the unread candidate tape. -/
theorem mount_two (q : List Bool) (direct avoid : List (List Bool)) (past rest : List Input)
    (src : RawCandidateLower.Cursor) (later : List Job)
    (dlen : ∀ b ∈ direct, b.length=q.length) (alen : ∀ b ∈ avoid, b.length=q.length) :
    execute tick (1+cost q.length direct.length+1+cost q.length avoid.length+1)
      (.entry (.gate (RawCandidateLower.lowerAt q later) src) ⟨past,block direct++block avoid++rest⟩) =
      (.paired (RawCandidateLower.lowerAt q later) src ⟨(block avoid).reverse++(block direct).reverse++past,rest⟩
        (.exclude true (mounted q direct)) (.exclude false (mounted q avoid)),[]) := by
  let saved : Saved := ⟨src,later⟩
  have E : tick (.entry (.gate (RawCandidateLower.lowerAt q later) src) ⟨past,block direct++block avoid++rest⟩) =
     (.boundary ⟨[],q⟩ ⟨past,block direct++(block avoid++rest)⟩ [] (.direct saved),[]) := by
    simp only [tick,RawCandidateLower.lowerAt,List.append_assoc,saved]
  have F := mount_block q direct past (block avoid++rest) (.direct saved) dlen
  have G := mount_block q avoid ((block direct).reverse++past) rest (.avoid saved (mounted q direct)) alen
  have Switch : execute tick 1
      (.complete ⟨[],q⟩ ⟨(block direct).reverse++past,block avoid++rest⟩ (mounted q direct) (.direct saved)) =
      (.boundary ⟨[],q⟩ ⟨(block direct).reverse++past,block avoid++rest⟩ [] (.avoid saved (mounted q direct)),[]) := rfl
  have P : execute tick (1+cost q.length direct.length)
      (.entry (.gate (RawCandidateLower.lowerAt q later) src) ⟨past,block direct++block avoid++rest⟩) =
      (.complete ⟨[],q⟩ ⟨(block direct).reverse++past,block avoid++rest⟩ (mounted q direct) (.direct saved),[]) := by
    rw [Nat.add_comm 1,execute.eq_2,E]
    simp only [F,List.nil_append]
  rw [execute_add,execute_add,execute_add]
  simp only [P,Switch,G,List.nil_append]
  simp [execute,tick,saved,RawCandidateLower.lowerAt,List.append_assoc]

private theorem paired_canonical (w q b : Nat) :
    pairs (canonicalBits w q) (canonicalBits w b)=(encode w q b 0).map ConductorGateTape.Exclusion.Cell.pair := by
  induction w generalizing q b with
  | zero => rfl
  | succ w ih =>
    change pairBit (low q) (low b)::pairs (canonicalBits w (q/2)) (canonicalBits w (b/2)) =
      pairBit (low q) (low b)::(encode w (q/2) (b/2) 0).map ConductorGateTape.Exclusion.Cell.pair
    rw [ih]

private theorem layout_canonical (w q : Nat) (ys : List Nat) :
    layout (canonicalBits w q) (ys.map (canonicalBits w)) =
      ConductorGateTape.Exclusion.layout w q ys := by
  induction ys with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,layout,ConductorGateTape.Exclusion.layout,paired_canonical,ih]

theorem mounted_canonical (w q : Nat) (ys : List Nat) :
    mounted (canonicalBits w q) (ys.map (canonicalBits w)) =
      ConductorGateTape.Exclusion.start w q ys [] := by
  simp only [mounted,ConductorGateTape.Exclusion.start,layout_canonical]

/-- Exact operand equality with both original equality jobs, of which
only the direct word count is fixed. The original lower gate cursor
has been restored and the unconsumed raw candidate suffix survives. -/
theorem original_exclusions (w q r p : Nat) (avoid : List Nat) (past rest : List Input)
    (src : RawCandidateLower.Cursor) (later : List Job) :
    let qBits := canonicalBits w q
    let direct := [r,p].map (canonicalBits w)
    let other := avoid.map (canonicalBits w)
    execute tick (1+cost w 2+1+cost w avoid.length+1)
      (.entry (.gate (RawCandidateLower.lowerAt qBits later) src) ⟨past,block direct++block other++rest⟩) =
      (.paired (RawCandidateLower.lowerAt qBits later) src
        ⟨(block other).reverse++(block direct).reverse++past,rest⟩
        (.exclude true (ConductorGateTape.Exclusion.start w q [r,p] []))
        (.exclude false (ConductorGateTape.Exclusion.start w q avoid [])),[]) := by
  have W (q : Nat) : (canonicalBits w q).length=w := by simp [canonicalBits,encode_length]
  have D : ∀ b ∈ [r,p].map (canonicalBits w), b.length=(canonicalBits w q).length := by
    intro b hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    rw [W,W]
  have A : ∀ b ∈ avoid.map (canonicalBits w), b.length=(canonicalBits w q).length := by
    intro b hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    rw [W,W]
  have E := mount_two (canonicalBits w q) ([r,p].map (canonicalBits w)) (avoid.map (canonicalBits w))
    past rest src later D A
  simpa only [W,List.length_map,List.length_cons,List.length_nil,mounted_canonical] using E

/-- Running an assembled operand uses the original equality submachine.
An early match short circuits its already built pair tape. -/
theorem exclusion_job_clock (primary : Bool) (s : Exclusion) (n : Nat) :
    let z := execute ConductorGateTape.Exclusion.tick n s
    execute ConductorGateTape.jobTick n (.exclude primary s) = (.exclude primary z.1,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [ConductorGateTape.jobTick,ih]

end PrimeFieldSetupLedger.RawCandidateExclusions
