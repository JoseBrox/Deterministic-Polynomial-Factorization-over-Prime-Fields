import FactorizationAlgebra.PublicHigherCutoffDegree

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffWidth

open PublicHigherNormalizeRows (Row)
open UnaryIndexTape (ready start carryStart repeatInc scanTime carried inc)

private def modulus (r : Row) (w : WordHead) : Row :=
  {r with frame := {r.frame with modulus := w}}

@[simp] private theorem mod_head (r : Row) (w : WordHead) : (modulus r w).frame.modulus = w := rfl
@[simp] private theorem mod_twice (r : Row) (w v : WordHead) :
    modulus (modulus r w) v = modulus r v := rfl
private theorem mod_same (r : Row) : modulus r r.frame.modulus = r := by cases r; rfl

/-- The prior controller's degree counter is kept unchanged. The new
counter has a distinct lane, parked blank from ingress until sizing. -/
inductive State where
  | prior (s : PublicHigherCutoffDegree.State) (w : UnaryIndexTape.State)
  | measure (r : Row) (d w : UnaryIndexTape.State)
  | back (r : Row) (d w : UnaryIndexTape.State)
  | sized (r : Row) (d w : UnaryIndexTape.State)
  | bad (r : Row) (d w : UnaryIndexTape.State)

private def measureTick (r : Row) (d w : UnaryIndexTape.State) : State :=
  match w.mode with
  | .initLow | .initHigh =>
      match r.frame.modulus.rest with
      | b :: xs => .measure (modulus r ⟨b :: r.frame.modulus.past,xs⟩) d (UnaryIndexTape.tick w).1
      | [] => .bad r d w
  | .ready =>
      match r.frame.modulus.rest with
      | b :: xs => .measure (modulus r ⟨b :: r.frame.modulus.past,xs⟩) d {w with mode := .carry}
      | [] => .back r d w
  | .hit | .bad => .bad r d w
  | _ => .measure r d (UnaryIndexTape.tick w).1

private def previous : PublicHigherCutoffDegree.State → Option (Row × UnaryIndexTape.State)
  | .size r d => some (r,d)
  | _ => none

/-- The first two seed rows also advance over the first two occupied cells.
In particular an occupied false bit is not end-of-file, in either scan. -/
def tick : State → State × List Bool
  | .prior s w =>
      match previous s with
      | some (r,d) => (measureTick r d w,[])
      | none =>
          let a := PublicHigherCutoffDegree.tick s
          (.prior a.1 w,a.2)
  | .measure r d w => (measureTick r d w,[])
  | .back r d w =>
      match r.frame.modulus.past with
      | [] => (.sized r d w,[])
      | b :: xs => (.back (modulus r ⟨xs,b :: r.frame.modulus.rest⟩) d w,[])
  | s@(.sized _ _ _) | s@(.bad _ _ _) => (s,[])

private theorem silent {s z : State} (h : tick s = (z,[])) (t : ℕ) :
    execute tick (t+1) s = execute tick t z := by simp only [execute.eq_2,h,List.nil_append]
private theorem join {s z r : State} {i j : ℕ}
    (hi : execute tick i s = (z,[])) (hj : execute tick j z = (r,[])) :
    execute tick (i+j) s = (r,[]) := by rw [execute_add,hi]; exact hj

private theorem seed_exact (r : Row) (d : UnaryIndexTape.State) (a b : Bool) (xs : List Bool) :
    execute tick 5 (.prior (.size (modulus r ⟨[],a::b::xs⟩) d) (start [])) =
      (.measure (modulus r ⟨[b,a],xs⟩) d (ready [] [false,true]),[]) := rfl

private def noSeed (w : UnaryIndexTape.State) : Prop :=
  w.mode ≠ .initLow ∧ w.mode ≠ .initHigh ∧ w.flags = []

private theorem next_noSeed (w : UnaryIndexTape.State) (hw : noSeed w) :
    noSeed (UnaryIndexTape.tick w).1 := by
  rcases w with ⟨m,fs,l,r⟩
  obtain ⟨hlo,hhi,hfs⟩ := hw
  change fs = [] at hfs
  subst fs
  cases m <;> cases l <;> cases r with
  | nil => simp_all [noSeed,UnaryIndexTape.tick,UnaryIndexTape.moveLeft]
  | cons c cs =>
    cases c with
    | mark => simp_all [noSeed,UnaryIndexTape.tick]
    | bit b => cases b <;> simp_all [noSeed,UnaryIndexTape.tick,UnaryIndexTape.moveLeft]

private theorem work_lift (r : Row) (d : UnaryIndexTape.State) (t : ℕ)
    (w : UnaryIndexTape.State) (bs : List Bool) (hNo : noSeed w) (hflags : w.flags = [])
    (h : execute UnaryIndexTape.tick t w = (ready [] bs,[])) :
    execute tick t (.measure r d w) = (.measure r d (ready [] bs),[]) := by
  apply PublicHigherCutoffDegree.lift_no_flags tick (State.measure r d) noSeed next_noSeed _ t w bs hNo hflags h
  intro z ha hr hb hh
  cases hm : z.mode <;> simp_all [noSeed,tick,measureTick]

private theorem one (r : Row) (d : UnaryIndexTape.State) (p rs bs : List Bool) (b : Bool) :
    execute tick (2 * carried bs + 3) (.measure (modulus r ⟨p,b::rs⟩) d (ready [] bs)) =
      (.measure (modulus r ⟨b::p,rs⟩) d (ready [] (inc bs)),[]) := by
  have ht : tick (.measure (modulus r ⟨p,b::rs⟩) d (ready [] bs)) =
      (.measure (modulus r ⟨b::p,rs⟩) d (carryStart [] bs []),[]) := by
    simp [tick,measureTick,ready,carryStart,UnaryIndexTape.cells]
  have hw := work_lift (modulus r ⟨b::p,rs⟩) d _ _ _
    (by change UnaryIndexTape.Mode.carry ≠ .initLow ∧ UnaryIndexTape.Mode.carry ≠ .initHigh ∧ ([] : List Bool) = []; decide) rfl (UnaryIndexTape.run_carry bs [] [])
  rw [show 2 * carried bs + 3 = (2 * carried bs + 2) + 1 by omega, silent ht]
  simpa only [List.length_nil,Nat.add_zero,List.reverse_nil,List.nil_append] using hw

private theorem count_exact (r : Row) (d : UnaryIndexTape.State) (xs p bs : List Bool) :
    execute tick (scanTime xs.length bs) (.measure (modulus r ⟨p,xs⟩) d (ready [] bs)) =
      (.back (modulus r ⟨xs.reverse++p,[]⟩) d (ready [] (repeatInc xs.length bs)),[]) := by
  induction xs generalizing p bs with
  | nil => simp [scanTime,repeatInc,ready,execute,tick,measureTick]
  | cons b xs ih =>
      rw [List.length_cons,scanTime,repeatInc,execute_add,one]
      change execute tick _ (.measure (modulus r ⟨b::p,xs⟩) d (ready [] (inc bs))) = _
      rw [ih]
      simp [List.reverse_cons,List.append_assoc]

private theorem back_exact (r : Row) (d w : UnaryIndexTape.State) (seen rs : List Bool) :
    execute tick (seen.length+1) (.back (modulus r ⟨seen,rs⟩) d w) =
      (.sized (modulus r ⟨[],seen.reverse++rs⟩) d w,[]) := by
  induction seen generalizing rs with
  | nil => simp [execute,tick]
  | cons b xs ih =>
      have h : tick (.back (modulus r ⟨b::xs,rs⟩) d w) =
        (.back (modulus r ⟨xs,b::rs⟩) d w,[]) := by simp [tick]
      rw [List.length_cons,silent h,ih]
      simp [List.reverse_cons,List.append_assoc]

def widthCost (k : ℕ) : ℕ := 5 + scanTime k [false,true] + (k+2+1)

/-- Count the already mounted word, including its occupied high zero,
then restore the entire word with its original head and the same degree. -/
theorem width_exact (r : Row) (d : UnaryIndexTape.State) (a b : Bool) (xs : List Bool)
    (hh : r.frame.modulus = ⟨[],a::b::xs⟩) :
    execute tick (widthCost xs.length) (.prior (.size r d) (start [])) =
      (.sized r d (ready [] (repeatInc xs.length [false,true])),[]) := by
  have hR : modulus r ⟨[],a::b::xs⟩ = r := by rw [← hh,mod_same]
  have hS := seed_exact r d a b xs
  rw [hR] at hS
  have hC := count_exact r d xs [b,a] [false,true]
  have hB := back_exact r d (ready [] (repeatInc xs.length [false,true])) (xs.reverse ++ [b,a]) []
  simp only [List.length_append,List.length_reverse,List.length_cons,List.length_nil,
    List.reverse_append,List.reverse_cons,List.reverse_nil,List.reverse_reverse,List.nil_append,
    List.cons_append,List.append_nil,hR] at hB
  exact join (join hS hC) hB

private theorem width_inc_tail_true (xs : List Bool) :
    ∃ ys, inc (xs ++ [true]) = ys ++ [true] := by
  induction xs with
  | nil => exact ⟨[false],rfl⟩
  | cons b xs ih =>
    cases b with
    | false => exact ⟨true::xs,rfl⟩
    | true =>
      obtain ⟨ys,E⟩ := ih
      exact ⟨false::ys,congrArg (List.cons false) E⟩

private theorem width_repeat_tail_true (j : Nat) (xs : List Bool) :
    ∃ ys, repeatInc j (xs ++ [true]) = ys ++ [true] := by
  induction j generalizing xs with
  | zero => exact ⟨xs,rfl⟩
  | succ j ih =>
    obtain ⟨ys,E⟩ := width_inc_tail_true xs
    simpa only [repeatInc,E] using ih ys

private theorem width_tail_true_bounds (xs : List Bool) :
    2^xs.length ≤ UnaryIndexTape.value (xs ++ [true]) ∧
      UnaryIndexTape.value (xs ++ [true]) < 2^(xs.length+1) := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    change 2^(xs.length+1) ≤ (if b then 1 else 0)+2*UnaryIndexTape.value (xs++[true]) ∧
      (if b then 1 else 0)+2*UnaryIndexTape.value (xs++[true]) < 2^(xs.length+1+1)
    have hbit : (if b then 1 else 0 : Nat) ≤ 1 := by cases b <;> decide
    simp only [Nat.pow_succ] at ih ⊢
    omega

/-- Exact first counting run, with the size bound on the same returned ruler. -/
theorem width_exact_short (r : Row) (d : UnaryIndexTape.State) (a b : Bool) (xs : List Bool)
    (hh : r.frame.modulus = ⟨[],a::b::xs⟩) :
    let bs := repeatInc xs.length [false,true]
    let m := xs.length+2
    execute tick (widthCost xs.length) (.prior (.size r d) (start [])) =
      (.sized r d (ready [] bs),[]) ∧
    UnaryIndexTape.value bs = m ∧ m < 2^bs.length ∧ 2^bs.length ≤ 2*m := by
  intro bs m
  have V : UnaryIndexTape.value bs=m := by
    change UnaryIndexTape.value (repeatInc xs.length [false,true])=xs.length+2
    rw [UnaryIndexTape.repeatInc_value]
    change 2+xs.length=xs.length+2
    omega
  obtain ⟨pre,E⟩ := width_repeat_tail_true xs.length [false]
  change bs = pre ++ [true] at E
  have L : bs.length=pre.length+1 := by simp [E]
  have H := width_tail_true_bounds pre
  rw [← E,V] at H
  refine ⟨width_exact r d a b xs hh,V,?_,?_⟩
  · rw [L]
    exact H.2
  · rw [L,Nat.pow_succ]
    omega

theorem modulus_two_suffix (r : Row) (d : UnaryIndexTape.State)
    (hh : r.frame.modulus = ⟨[],[false,true]⟩) :
    execute tick 9 (.prior (.size r d) (start [])) = (.sized r d (ready [] [false,true]),[]) :=
  width_exact r d false true [] hh

theorem modulus_seven_suffix (r : Row) (d : UnaryIndexTape.State)
    (hh : r.frame.modulus = ⟨[],[true,true,true,false]⟩) :
    execute tick 21 (.prior (.size r d) (start [])) =
      (.sized r d (ready [] [false,false,true]),[]) :=
  width_exact r d true true [true,false] hh

private theorem size_prior (s : PublicHigherCutoffDegree.State) (r : Row) (d w : UnaryIndexTape.State) (t : ℕ)
    (H : execute PublicHigherCutoffDegree.tick t s = (.size r d,(execute PublicHigherCutoffDegree.tick t s).2)) :
    ∃ k ≤ t, execute tick k (.prior s w) = (.prior (.size r d) w,(execute PublicHigherCutoffDegree.tick t s).2) := by
  induction t generalizing s with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq,and_true] at H
    subst s
    exact ⟨0,by decide,rfl⟩
  | succ t ih =>
    cases P : previous s with
    | some z =>
      obtain ⟨r₀,d₀⟩ := z
      have E : s = .size r₀ d₀ := by
        cases s <;> simp only [previous,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at P
        rcases P with ⟨rfl,rfl⟩
        rfl
      subst s
      have O (i : ℕ) : execute PublicHigherCutoffDegree.tick i (.size r₀ d₀) = (.size r₀ d₀,[]) := by
        induction i with
        | zero => rfl
        | succ i ih => simp only [execute.eq_2,PublicHigherCutoffDegree.tick,ih,List.nil_append]
      rw [O] at H ⊢
      have H' := PublicHigherCutoffDegree.State.size.inj (congrArg Prod.fst H)
      obtain ⟨rfl,rfl⟩ := H'
      exact ⟨0,Nat.zero_le _,rfl⟩
    | none =>
      let a := PublicHigherCutoffDegree.tick s
      have J : (execute PublicHigherCutoffDegree.tick t a.1).1 = .size r d := congrArg Prod.fst H
      obtain ⟨k,hk,K⟩ := ih a.1 (Prod.ext J rfl)
      refine ⟨k+1,by omega,?_⟩
      simp only [a] at K
      simp only [execute.eq_2,tick,P,K]

/-- Compose with the first reached degree handoff on the same board,
including the exact emissions of the previous controller and the power
bracket on the very word returned by the mounted width counter. -/
theorem from_degree_extent_short (s : PublicHigherCutoffDegree.State) (r : Row) (d : UnaryIndexTape.State)
    (out : List Bool) (t : ℕ) (word : List Bool) (hlen : 2 ≤ word.length)
    (H : ChargedSegment PublicHigherCutoffDegree.tick s (.size r d) out t)
    (hh : r.frame.modulus = ⟨[],word⟩) :
    ∃ bs, UnaryIndexTape.value bs = word.length ∧ bs.length ≤ word.length ∧
      (word.length < 2^bs.length ∧ 2^bs.length ≤ 2*word.length) ∧
      ChargedSegment tick (.prior s (start [])) (.sized r d (ready [] bs)) out
        (t+(6*word.length-1)) := by
  rcases word with _ | ⟨a,word⟩
  · simp at hlen
  rcases word with _ | ⟨b,xs⟩
  · simp at hlen
  obtain ⟨i,hi,hrun⟩ := H
  have H' : execute PublicHigherCutoffDegree.tick i s =
      (.size r d,(execute PublicHigherCutoffDegree.tick i s).2) := by rw [hrun]
  obtain ⟨j,hj,hprior⟩ := size_prior s r d (start []) i H'
  rw [hrun] at hprior
  let bs := repeatInc xs.length [false,true]
  have Q := width_exact_short r d a b xs hh
  have hw : (a::b::xs).length = xs.length+2 := by
    simp only [List.length_cons]
  refine ⟨bs,?_,?_,?_,j + widthCost xs.length,?_,?_⟩
  · rw [hw]
    exact Q.2.1
  · have B := PublicHigherCutoffDegree.repeatInc_length_le xs.length [false,true]
    change bs.length ≤ 2+xs.length at B
    change bs.length ≤ xs.length+1+1
    omega
  · rw [hw]
    exact Q.2.2
  · have hb := UnaryIndexTape.scanTime_exact xs.length [false,true]
    change scanTime xs.length [false,true] + 2 * UnaryIndexTape.ones bs = 5*xs.length+1+2*1 at hb
    simp only [List.length_cons]
    unfold widthCost
    omega
  · simp only [execute_add,hprior,Q.1,List.append_nil,bs]

/-- Forget only the power bracket, retaining the same counted word and run. -/
theorem from_degree_extent (s : PublicHigherCutoffDegree.State) (r : Row) (d : UnaryIndexTape.State)
    (out : List Bool) (t : ℕ) (word : List Bool) (hlen : 2 ≤ word.length)
    (H : ChargedSegment PublicHigherCutoffDegree.tick s (.size r d) out t)
    (hh : r.frame.modulus = ⟨[],word⟩) :
    ∃ bs, UnaryIndexTape.value bs = word.length ∧ bs.length ≤ word.length ∧
      ChargedSegment tick (.prior s (start [])) (.sized r d (ready [] bs)) out
        (t+(6*word.length-1)) := by
  obtain ⟨bs,V,L,_,run⟩ := from_degree_extent_short s r d out t word hlen H hh
  exact ⟨bs,V,L,run⟩

/-- The legacy width port forgets only the extent of the same word. -/
theorem from_degree (s : PublicHigherCutoffDegree.State) (r : Row) (d : UnaryIndexTape.State)
    (out : List Bool) (t : ℕ) (word : List Bool) (hlen : 2 ≤ word.length)
    (H : ChargedSegment PublicHigherCutoffDegree.tick s (.size r d) out t)
    (hh : r.frame.modulus = ⟨[],word⟩) :
    ∃ bs, UnaryIndexTape.value bs = word.length ∧
      ChargedSegment tick (.prior s (start [])) (.sized r d (ready [] bs)) out
        (t+(6*word.length-1)) := by
  obtain ⟨bs,V,_,run⟩ := from_degree_extent s r d out t word hlen H hh
  exact ⟨bs,V,run⟩

section Raw

open PublicHigherNormalizeRows (packetResult fixedRaw rowBudget)
open ResultReissue (exponentFold)
variable {p : ℕ} [Fact p.Prime]

def fromRaw (p : ℕ) (src : List Bool) : State :=
  .prior (PublicHigherCutoffDegree.fromRaw p src) (start [])

/-- Both cutoff size factors are mounted by paid operations on the raw
normalized path. This does not evaluate the cutoff itself. -/
theorem raw_cutoff_sizes (pre : List (ZMod p)) (b : ZMod p) (h : 2 ≤ pre.length) (hb : b ≠ 0) :
    ∃ (e : List Bool) (r : Row) (out deg wid : List Bool),
      exponentFold e 0 = p-2 ∧ e.length = PublicNonmonicPowerIngress.mountedWidth p ∧
      r.fixed = fixedRaw pre b e ∧ r.output = ⟨[],packetResult pre b⟩ ∧
      r.frame.modulus = ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      UnaryIndexTape.value deg = pre.length+1 ∧
      UnaryIndexTape.value wid = PublicNonmonicPowerIngress.mountedWidth p ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre b).flatten)
        (.sized r (ready [] deg) (ready [] wid)) out
        (rowBudget pre b e+6*pre.length+6+(6*PublicNonmonicPowerIngress.mountedWidth p-1)) := by
  let m := PublicNonmonicPowerIngress.mountedWidth p
  let word := canonicalBits m p
  have hlen : word.length = m := canonicalBits_length _ _
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hm : 2 ≤ m := by
    change 2 ≤ Nat.clog 2 p + 1
    have H := Nat.clog_pos (b := 2) (by decide) hp
    omega
  obtain ⟨e,r,out,deg,he,hl,hf,hout,hmod,hd,J⟩ := PublicHigherCutoffDegree.raw_cutoff_degree pre b h hb
  obtain ⟨wid,hw,K⟩ := from_degree _ r (ready [] deg) out _ word (hlen.symm ▸ hm) J hmod
  rw [hlen] at hw K
  exact ⟨e,r,out,deg,wid,he,hl,hf,hout,hmod,hd,hw,K⟩

end Raw
end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffWidth
