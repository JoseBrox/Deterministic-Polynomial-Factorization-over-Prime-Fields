import FactorizationAlgebra.MountedToomContribution

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- At fixed arity, one physical read-only sample tape per site and one
physical unary delay tape per row. The controller does not model these
bank slots as a random-access array on a tape. -/
structure ToomSampleBank (n : Nat) where
  samples : Fin n → WordHead
  delays : Fin n → WordHead

structure ToomInactiveBank (n : Nat) (row site : Fin n) where
  samples : {i : Fin n // i ≠ site} → WordHead
  delays : {j : Fin n // j ≠ row} → WordHead

private def detachToom {n : Nat} (b : ToomSampleBank n) (row site : Fin n) :
    ToomInactiveBank n row site :=
  ⟨fun i => b.samples i.val,fun j => b.delays j.val⟩

private def attachToom {n : Nat} {row site : Fin n} (b : ToomInactiveBank n row site)
    (delay sample : WordHead) : ToomSampleBank n :=
  ⟨fun i => if h : i = site then sample else b.samples ⟨i,h⟩,
    fun j => if h : j = row then delay else b.delays ⟨j,h⟩⟩

private theorem attachDetach {n : Nat} (b : ToomSampleBank n) (row site : Fin n) :
    attachToom (detachToom b row site) (b.delays row) (b.samples site) = b := by
  have H (f : Fin n → WordHead) (j : Fin n) : (fun i => if i = j then f j else f i) = f := by
    funext i
    by_cases E : i = j
    · simp [E]
    · simp [E]
  cases b
  simp only [attachToom,detachToom,dite_eq_ite,H]

private theorem positiveToomArity {n : Nat} (i : Fin (n*n)) : 0 < n := by
  have H := i.isLt
  by_contra C
  have E : n = 0 := by omega
  simp [E] at H

def toomScheduleRow {n : Nat} (i : Fin (n*n)) : Fin n :=
  ⟨i.val/n,(Nat.div_lt_iff_lt_mul (positiveToomArity i)).mpr i.isLt⟩

def toomScheduleSite {n : Nat} (i : Fin (n*n)) : Fin n :=
  ⟨i.val%n,Nat.mod_lt _ (positiveToomArity i)⟩

private theorem toomScheduleRank {n : Nat} (i : Fin (n*n)) :
    (toomScheduleRow i).val*n+(toomScheduleSite i).val = i.val := by
  change i.val/n*n+i.val%n = i.val
  rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]

/-- Selection of an entry and advancement of the program counter are
fixed finite-control table steps. The table entries below are constants,
not per-entry host arithmetic on the mounted sample words. -/
def frozenToomWeights (n : Nat) (row site : Fin n) : Int := toomWeight n row.val site.val

inductive ToomInterpolationState {n : Nat} (weights : Fin n → Fin n → Int) where
  | choose (count : Fin (n*n+1)) (bank : ToomSampleBank n) (acc : WordHead)
  | active (i : Fin (n*n)) (bank : ToomInactiveBank n (toomScheduleRow i) (toomScheduleSite i))
      (s : SignedContributionState (weights (toomScheduleRow i) (toomScheduleSite i)))
  | ready (bank : ToomSampleBank n) (acc : WordHead)

private def toomNext {n : Nat} (i : Fin (n*n)) : Fin (n*n+1) :=
  ⟨i.val+1,by have := i.isLt; omega⟩

private def toomLocalDone {c : Int} (s : SignedContributionState c) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private theorem toomLocalIdle {c : Int} (s : SignedContributionState c) (h : toomLocalDone s = true) :
    fixedContributionTick s = (s,[]) := by
  cases s with
  | mk phase _ _ _ => cases phase <;> first | rfl | contradiction

private def beginToomEntry {n : Nat} (weights : Fin n → Fin n → Int)
    (i : Fin (n*n)) (bank : ToomSampleBank n) (acc : WordHead) :
    ToomInterpolationState weights :=
  let j := toomScheduleRow i
  let k := toomScheduleSite i
  .active i (detachToom bank j k)
    ⟨.scan (fixedCarryZero (weights j k)),acc,bank.delays j,bank.samples k⟩

private def endToomEntry {n : Nat} {weights : Fin n → Fin n → Int} (i : Fin (n*n))
    (bank : ToomInactiveBank n (toomScheduleRow i) (toomScheduleSite i))
    (s : SignedContributionState (weights (toomScheduleRow i) (toomScheduleSite i))) :
    ToomInterpolationState weights :=
  .choose (toomNext i) (attachToom bank s.delay s.sample) s.accumulator

private def route {A S : Type} (f : A → A × List Bool) (done : A → Bool)
    (stay exit : A → S) (a : A) : S × List Bool :=
  if done a then (exit a,[])
  else let u := f a; (stay u.1,u.2)

/-- The selected heads leave the inactive bank while the live submachine
owns them. Returned pointers are taken from the actual completed
submachine. The only other activity is a bounded control transition. -/
def toomInterpolationTick {n : Nat} (weights : Fin n → Fin n → Int) :
    ToomInterpolationState weights → ToomInterpolationState weights × List Bool
  | .choose count bank acc =>
    if h : count.val < n*n then (beginToomEntry weights ⟨count.val,h⟩ bank acc,[])
    else (.ready bank acc,[])
  | .active i bank s => route fixedContributionTick toomLocalDone (.active i bank) (endToomEntry i bank) s
  | s@(.ready _ _) => (s,[])

/-- Reusable routing proof. A ready local phase can stutter in its own
semantics, but the outer controller charges only the first real exit. -/
theorem toomChargedRoute {A S : Type} (f : A → A × List Bool) (g : S → S × List Bool)
    (done : A → Bool) (stay exit : A → S)
    (idle : ∀ a, done a = true → f a = (a,[]))
    (advance : ∀ a, done a = false → g (stay a) = (stay (f a).1,(f a).2))
    (switch : ∀ a, done a = true → g (stay a) = (exit a,[]))
    {start stop : A} {k : Nat}
    (run : execute f k start = (stop,[])) (finish : done stop = true) :
    ChargedSegment g (stay start) (exit stop) [] (k+1) := by
  induction k generalizing start with
  | zero =>
    cases run
    exact ⟨1,by omega,by simp [execute,switch _ finish]⟩
  | succ k ih =>
    cases F : done start with
    | true =>
      have I (n : Nat) : execute f n start = (start,[]) := by
        induction n with
        | zero => rfl
        | succ n ih => simp only [execute.eq_2,idle start F,ih,List.nil_append]
      rw [I] at run
      cases run
      exact ⟨1,by omega,by simp [execute,switch _ F]⟩
    | false =>
      have E := congrArg Prod.fst run
      have O := congrArg Prod.snd run
      rw [execute.eq_2] at E O
      change (f start).2 ++ (execute f k (f start).1).2 = [] at O
      obtain ⟨O₁,O₂⟩ := List.append_eq_nil_iff.mp O
      obtain ⟨l,hl,L⟩ := ih (start := (f start).1) (Prod.ext E O₂)
      refine ⟨l+1,by omega,?_⟩
      rw [execute.eq_2,advance _ F]
      simp only [L,O₁,List.nil_append]

def preparedToomSampleBank {n : Nat} (samples delays : Fin n → List Bool) : ToomSampleBank n :=
  ⟨fun i => ⟨[],samples i⟩,fun j => ⟨[],delays j⟩⟩

private theorem toomEntryReceipt {n : Nat} (p : Fin (n*n)) (weights : Fin n → Fin n → Int)
    (ys ds : Fin n → List Bool) (acc result : List Bool) (u : Nat)
    (H : execute fixedContributionTick u
      (fixedContributionInput (weights (toomScheduleRow p) (toomScheduleSite p))
        acc (ds (toomScheduleRow p)) (ys (toomScheduleSite p))) =
        (⟨.ready,⟨[],result⟩,⟨[],ds (toomScheduleRow p)⟩,⟨[],ys (toomScheduleSite p)⟩⟩,[])) :
    let bank := preparedToomSampleBank ys ds
    ChargedSegment (toomInterpolationTick weights)
      (.choose ⟨p.val,by have := p.isLt; omega⟩ bank ⟨[],acc⟩)
      (.choose (toomNext p) bank ⟨[],result⟩) [] (u+2) := by
  let bank := preparedToomSampleBank ys ds
  let middle := beginToomEntry weights p bank ⟨[],acc⟩
  have A : ChargedSegment (toomInterpolationTick weights)
      (.choose ⟨p.val,by have := p.isLt; omega⟩ bank ⟨[],acc⟩) middle [] 1 := by
    exact ⟨1,Nat.le_refl _,by simp [execute,toomInterpolationTick,p.isLt,middle]⟩
  have B : ChargedSegment (toomInterpolationTick weights)
      middle (.choose (toomNext p) bank ⟨[],result⟩) [] (u+1) := by
    let inactive := detachToom bank (toomScheduleRow p) (toomScheduleSite p)
    have W := toomChargedRoute fixedContributionTick (toomInterpolationTick weights) toomLocalDone
      (.active p inactive) (endToomEntry p inactive) toomLocalIdle
      (fun a h => by simp [toomInterpolationTick,route,h])
      (fun a h => by simp [toomInterpolationTick,route,h]) H rfl
    change ChargedSegment (toomInterpolationTick weights)
      middle (.choose (toomNext p) (attachToom inactive (bank.delays _) (bank.samples _))
        ⟨[],result⟩) [] (u+1) at W
    simpa only [inactive,attachDetach] using W
  obtain ⟨k,h,E⟩ := A.join B
  exact ⟨k,by omega,E⟩

/-- Mathematical mask of entries the bounded row-major program has
already visited. This proof-only observer is not evaluated in a tick. -/
def toomPrefixMask (n t : Nat) (j i : Nat) : Bool := decide (j*n+i < t)

private theorem divRank {n j i : Nat} (hn : 0 < n) (hi : i < n) :
    (j*n+i)/n = j := by
  rw [Nat.mul_comm j n,Nat.add_comm (n*j) i,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt hi,Nat.zero_add]

private theorem modRank {n j i : Nat} (hi : i < n) :
    (j*n+i)%n = i := by
  rw [Nat.mul_comm j n,Nat.add_comm (n*j) i,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

private theorem toomPrefixAdvance {n : Nat} (p : Fin (n*n)) (w : Nat) (samples : Nat → Int) :
    toomMaskedSum n w samples
        (toomInclude (toomPrefixMask n p.val) (toomScheduleRow p).val (toomScheduleSite p).val) =
      toomMaskedSum n w samples (toomPrefixMask n (p.val+1)) := by
  unfold toomMaskedSum
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg (fun z : Int => z <<< (w*j))
  apply Finset.sum_congr rfl
  intro i hi
  have E : j*n+i = p.val ↔ j = (toomScheduleRow p).val ∧ i = (toomScheduleSite p).val := by
    constructor
    · intro H
      change j = p.val/n ∧ i = p.val%n
      rw [← H,divRank (positiveToomArity p) (Finset.mem_range.mp hi),modRank (Finset.mem_range.mp hi)]
      exact ⟨rfl,rfl⟩
    · rintro ⟨H,J⟩
      rw [H,J,toomScheduleRank]
  by_cases H : j*n+i = p.val
  · have K := E.mp H
    simp [toomInclude,toomPrefixMask,K,toomScheduleRank]
  · have K := mt E.mpr H
    have X : (j*n+i < p.val+1) ↔ (j*n+i < p.val) := by omega
    simp [toomInclude,toomPrefixMask,K,X]

private theorem toomPrefixZero (n w : Nat) (samples : Nat → Int) :
    toomMaskedSum n w samples (toomPrefixMask n 0) = toomMaskedSum n w samples (fun _ _ => false) := by
  simp [toomPrefixMask,toomMaskedSum]

private theorem toomPrefixFull (n w : Nat) (samples : Nat → Int) :
    toomMaskedSum n w samples (toomPrefixMask n (n*n)) =
      toomMaskedSum n w samples (fun _ _ => true) := by
  unfold toomMaskedSum
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg (fun z : Int => z <<< (w*j))
  apply Finset.sum_congr rfl
  intro i hi
  have A := Finset.mem_range.mp hj
  have B := Finset.mem_range.mp hi
  have H : j*n+i < n*n := calc
    j*n+i < j*n+n := Nat.add_lt_add_left B _
    _ = (j+1)*n := (Nat.succ_mul _ _).symm
    _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)
  simp [toomPrefixMask,H]

def mountedToomInterpolationInput (n w sampleWidth : Nat) (ys ds : Fin n → List Bool) :
    ToomInterpolationState (frozenToomWeights n) :=
  .choose ⟨0,by omega⟩ (preparedToomSampleBank ys ds)
    ⟨[],List.replicate (toomAccumulatorWidth n w sampleWidth) false⟩

/-- A real chronological sweep of the first t row/site entries. The
semantic invariant uses precisely the visited-entry mask, one signed
accumulator is updated in place, and the complete read-only bank comes
back from every pass. The local read and rewind of the selected ruler and
sample are included in each 2L+2 receipt; the two routing transitions
give 2L+4 per entry. -/
theorem mountedToomInterpolationPrefix (n w sampleWidth t : Nat) (ht : t ≤ n*n)
    (samples : Nat → Int) (ys ds : Fin n → List Bool)
    (yz : ∀ i, (ys i).length ≤ sampleWidth)
    (yv : ∀ i, (represented id (ys i) : Int) = samples i.val)
    (dz : ∀ j, (ds j).length = w*j.val)
    (bound : ∀ i < n, (samples i).natAbs ≤ 2^sampleWidth) :
    let L := toomAccumulatorWidth n w sampleWidth
    ∃ acc : List Bool, acc.length = L ∧ signedWordValue acc = toomMaskedSum n w samples (toomPrefixMask n t) ∧
      ChargedSegment (toomInterpolationTick (frozenToomWeights n))
        (mountedToomInterpolationInput n w sampleWidth ys ds)
        (.choose ⟨t,by omega⟩ (preparedToomSampleBank ys ds) ⟨[],acc⟩) [] (t*(2*L+4)) := by
  let L := toomAccumulatorWidth n w sampleWidth
  induction t with
  | zero =>
    refine ⟨List.replicate L false,List.length_replicate,?_,⟨0,Nat.zero_le _,rfl⟩⟩
    rw [toomPrefixZero]
    exact mountedToomZeroAccumulator n w sampleWidth samples
  | succ t ih =>
    obtain ⟨a,Len,Prev,Run⟩ := ih (by omega)
    let p : Fin (n*n) := ⟨t,by omega⟩
    let j := toomScheduleRow p
    let i := toomScheduleSite p
    have Fresh : toomPrefixMask n t j.val i.val = false := by
      have Z : j.val*n+i.val = t := toomScheduleRank p
      simp [toomPrefixMask,Z]
    obtain ⟨next,NextLen,NextValue,NextRun⟩ := mountedToomContribution n w sampleWidth j.val i.val
      samples (toomPrefixMask n t) a (ds j) (ys i) j.isLt i.isLt Fresh Len
      (dz j) (yz i) (yv i) bound Prev
    have C := toomEntryReceipt p (frozenToomWeights n) ys ds a next (2*a.length+2) NextRun
    have V : signedWordValue next = toomMaskedSum n w samples (toomPrefixMask n (t+1)) :=
      NextValue.trans (toomPrefixAdvance p w samples)
    refine ⟨next,NextLen.trans Len,V,?_⟩
    obtain ⟨z,h,Z⟩ := Run.join C
    have CLen : (t+1)*(2*L+4) = t*(2*L+4)+(2*a.length+2+2) := by
      rw [Len,Nat.succ_mul]
    refine ⟨z,?_,Z⟩
    rw [CLen]
    exact h

/-- Complete fixed-arity mounted interpolation from an already-zeroed
accumulator and separately mounted sample/delay banks. No sample product,
delay preparation, or zero tape construction is included in this stage. -/
theorem mountedToomInterpolation (n w sampleWidth : Nat)
    (samples : Nat → Int) (ys ds : Fin n → List Bool)
    (yz : ∀ i, (ys i).length ≤ sampleWidth)
    (yv : ∀ i, (represented id (ys i) : Int) = samples i.val)
    (dz : ∀ j, (ds j).length = w*j.val)
    (bound : ∀ i < n, (samples i).natAbs ≤ 2^sampleWidth) :
    let L := toomAccumulatorWidth n w sampleWidth
    ∃ acc : List Bool, acc.length = L ∧
      signedWordValue acc = toomMaskedSum n w samples (fun _ _ => true) ∧
      ChargedSegment (toomInterpolationTick (frozenToomWeights n))
        (mountedToomInterpolationInput n w sampleWidth ys ds)
        (.ready (preparedToomSampleBank ys ds) ⟨[],acc⟩) [] (n*n*(2*L+4)+1) := by
  obtain ⟨acc,L,Value,H⟩ := mountedToomInterpolationPrefix n w sampleWidth (n*n) (Nat.le_refl _)
    samples ys ds yz yv dz bound
  let p : Fin (n*n+1) := ⟨n*n,by omega⟩
  have Z : ChargedSegment (toomInterpolationTick (frozenToomWeights n))
      (.choose p (preparedToomSampleBank ys ds) ⟨[],acc⟩)
      (.ready (preparedToomSampleBank ys ds) ⟨[],acc⟩) [] 1 := by
    exact ⟨1,Nat.le_refl _,by simp [execute,toomInterpolationTick,p]⟩
  exact ⟨acc,L,Value.trans (toomPrefixFull n w samples),H.join Z⟩

end PrimeFieldTapeLedger.ReducedAddTape
