import FactorizationAlgebra.PublicHigherNormalizeRows
import PrimeFieldFactorization.UnaryIndexTape

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffDegree

open PublicHigherNormalizeRows (Row)
open ConductorLiveAccumulation (Layout)

private def degree (r : Row) (w : WordHead) : Row :=
  {r with fixed := {r.fixed with degree := w}}

@[simp] private theorem degree_head (r : Row) (w : WordHead) :
    (degree r w).fixed.degree = w := rfl

@[simp] private theorem degree_twice (r : Row) (w v : WordHead) :
    degree (degree r w) v = degree r v := rfl

private theorem degree_same (r : Row) : degree r r.fixed.degree = r := by
  cases r
  rfl

/-- The extra counter lane is parked during normalization. Its discharged
cost starts only at the first literal normalized reply. -/
inductive State where
  | prior (s : PublicHigherNormalizeRows.State) (w : UnaryIndexTape.State)
  | first (r : Row) (w : UnaryIndexTape.State)
  | count (r : Row) (w : UnaryIndexTape.State)
  | back (r : Row) (w : UnaryIndexTape.State)
  | size (r : Row) (w : UnaryIndexTape.State)
  | bad (r : Row) (w : UnaryIndexTape.State)

private def previous : PublicHigherNormalizeRows.State → Option Row
  | .ready r => some r
  | _ => none

/-- Read only the current unary source head when the work counter is ready.
Move the source only on that dispatch. The existing carry and rewind steps
operate on the counter with the original packet and modulus parked. -/
def tick : State → State × List Bool
  | .prior s w =>
      match previous s with
      | some r => (.first r w,[])
      | none =>
          let a := PublicHigherNormalizeRows.tick s
          (.prior a.1 w,a.2)
  | .first r w =>
      match r.fixed.degree.rest with
      | true :: xs => (.count (degree r ⟨true :: r.fixed.degree.past,xs⟩) w,[])
      | _ => (.bad r w,[])
  | .count r w =>
      match w.mode with
      | .ready =>
          match r.fixed.degree.rest with
          | true :: xs => (.count (degree r ⟨true :: r.fixed.degree.past,xs⟩)
              {w with mode := .carry},[])
          | [] => (.back r w,[])
          | false :: _ => (.bad r w,[])
      | .bad | .hit => (.bad r w,[])
      | _ => (.count r (UnaryIndexTape.tick w).1,[])
  | .back r w =>
      match r.fixed.degree.past with
      | [] => (.size r w,[])
      | true :: xs => (.back (degree r ⟨xs,true :: r.fixed.degree.rest⟩) w,[])
      | false :: _ => (.bad r w,[])
  | s@(.size _ _) | s@(.bad _ _) => (s,[])

private theorem counter_empty (w : UnaryIndexTape.State) (h : w.flags = []) :
    (UnaryIndexTape.tick w).1.flags = [] := by
  rcases w with ⟨m,fs,l,r⟩
  change fs = [] at h
  subst fs
  cases m <;> cases l <;> cases r with
  | nil => rfl
  | cons c cs =>
    cases c with
    | mark => rfl
    | bit b => cases b <;> rfl

private theorem work_stutters (w : UnaryIndexTape.State) (h : w.mode = .bad ∨ w.mode = .hit)
    (t : ℕ) : execute UnaryIndexTape.tick t w = (w,[]) := by
  have H : UnaryIndexTape.tick w = (w,[]) := by rcases h with h | h <;> simp [UnaryIndexTape.tick,h]
  induction t with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,H,ih,List.nil_append]

private theorem silent {s z : State} (h : tick s = (z,[])) (t : ℕ) :
    execute tick (t+1) s = execute tick t z := by
  simp only [execute.eq_2,h,List.nil_append]

private theorem join {s z r : State} {i j : ℕ}
    (hi : execute tick i s = (z,[])) (hj : execute tick j z = (r,[])) :
    execute tick (i+j) s = (r,[]) := by
  rw [execute_add,hi]
  exact hj

/-- Transfer a counter run up to its ready boundary without consuming
any fake flag on that boundary. The caller supplies its local parked step. -/
theorem lift_no_flags {S : Type} (step : S → S × List Bool)
    (wrap : UnaryIndexTape.State → S)
    (allow : UnaryIndexTape.State → Prop)
    (closed : ∀ w, allow w → allow (UnaryIndexTape.tick w).1)
    (work : ∀ w, allow w → w.mode ≠ .ready → w.mode ≠ .bad → w.mode ≠ .hit →
      step (wrap w) = (wrap (UnaryIndexTape.tick w).1,[]))
    (t : ℕ) (w : UnaryIndexTape.State) (bs : List Bool) (ha : allow w) (hflags : w.flags = [])
    (h : execute UnaryIndexTape.tick t w = (UnaryIndexTape.ready [] bs,[])) :
    execute step t (wrap w) = (wrap (UnaryIndexTape.ready [] bs),[]) := by
  induction t generalizing w with
  | zero => exact congrArg (fun a : UnaryIndexTape.State × List Bool => (wrap a.1,a.2)) h
  | succ t ih =>
    cases hm : w.mode with
    | ready =>
        let z := {w with mode := UnaryIndexTape.Mode.bad}
        have E : UnaryIndexTape.tick w = (z,[]) := by simp [UnaryIndexTape.tick,hm,hflags,z]
        rw [UnaryIndexTape.silent E,work_stutters z (.inl rfl)] at h
        have hh := congrArg (fun a => a.1.mode) h
        exact (by cases hh)
    | bad =>
        rw [work_stutters _ (.inl hm)] at h
        have hh := congrArg (fun a => a.1.mode) h
        change w.mode = .ready at hh
        rw [hm] at hh
        exact (by cases hh)
    | hit =>
        rw [work_stutters _ (.inr hm)] at h
        have hh := congrArg (fun a => a.1.mode) h
        change w.mode = .ready at hh
        rw [hm] at hh
        exact (by cases hh)
    | _ =>
        let z := (UnaryIndexTape.tick w).1
        have e : UnaryIndexTape.tick w = (z,[]) := by cases w; rfl
        rw [UnaryIndexTape.silent e] at h
        have hTick : step (wrap w) = (wrap z,[]) :=
          work w ha (by rw [hm]; decide) (by rw [hm]; decide) (by rw [hm]; decide)
        rw [execute.eq_2,hTick]
        simpa only [List.nil_append] using ih z (closed w ha) (counter_empty w hflags) h

private theorem work_lift (r : Row) (t : ℕ) (w : UnaryIndexTape.State) (bs : List Bool)
    (hflags : w.flags = [])
    (h : execute UnaryIndexTape.tick t w = (UnaryIndexTape.ready [] bs,[])) :
    execute tick t (.count r w) = (.count r (UnaryIndexTape.ready [] bs),[]) := by
  apply lift_no_flags tick (State.count r) (fun _ => True) (fun _ _ => trivial) _ t w bs trivial hflags h
  intro z _ hr hb hh
  cases hm : z.mode <;> simp_all [tick]

private theorem one (r : Row) (p rs bs : List Bool) :
    execute tick (2 * UnaryIndexTape.carried bs + 3) (.count (degree r ⟨p,true::rs⟩) (UnaryIndexTape.ready [] bs)) =
      (.count (degree r ⟨true::p,rs⟩) (UnaryIndexTape.ready [] (UnaryIndexTape.inc bs)),[]) := by
  have ht : tick (.count (degree r ⟨p,true::rs⟩) (UnaryIndexTape.ready [] bs)) =
      (.count (degree r ⟨true::p,rs⟩) (UnaryIndexTape.carryStart [] bs []),[]) := by
    simp [tick,UnaryIndexTape.ready,UnaryIndexTape.carryStart,UnaryIndexTape.cells]
  have hw := work_lift (degree r ⟨true::p,rs⟩) _ _ _ rfl (UnaryIndexTape.run_carry bs [] [])
  rw [show 2 * UnaryIndexTape.carried bs + 3 = (2 * UnaryIndexTape.carried bs + 2) + 1 by omega,execute.eq_2,ht]
  simpa only [List.length_nil,Nat.add_zero,List.reverse_nil,List.nil_append] using hw

private theorem count_exact (k : ℕ) (r : Row) (p bs : List Bool) :
    execute tick (UnaryIndexTape.scanTime k bs) (.count (degree r ⟨p,List.replicate k true⟩) (UnaryIndexTape.ready [] bs)) =
      (.back (degree r ⟨List.replicate k true ++ p,[]⟩) (UnaryIndexTape.ready [] (UnaryIndexTape.repeatInc k bs)),[]) := by
  induction k generalizing p bs with
  | zero => simp [UnaryIndexTape.scanTime,UnaryIndexTape.repeatInc,UnaryIndexTape.ready,execute,tick]
  | succ k ih =>
      rw [UnaryIndexTape.scanTime,UnaryIndexTape.repeatInc]
      conv_lhs => rw [List.replicate_succ]
      rw [execute_add,one]
      change execute tick _ (.count (degree r ⟨true::p,List.replicate k true⟩)
        (UnaryIndexTape.ready [] (UnaryIndexTape.inc bs))) = _
      rw [ih]
      simp only [List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem back_exact (k : ℕ) (r : Row) (rs : List Bool) (w : UnaryIndexTape.State) :
    execute tick (k+1) (.back (degree r ⟨List.replicate k true,rs⟩) w) =
      (.size (degree r ⟨[],List.replicate k true ++ rs⟩) w,[]) := by
  induction k generalizing rs with
  | zero => simp [execute,tick]
  | succ k ih =>
      conv_lhs => rw [List.replicate_succ]
      have h : tick (.back (degree r ⟨true :: List.replicate k true,rs⟩) w) =
        (.back (degree r ⟨List.replicate k true,true :: rs⟩) w,[]) := by simp [tick]
      rw [silent h,ih]
      simp only [List.replicate_succ',List.append_assoc,List.singleton_append]

def degreeCost (k : ℕ) : ℕ := 1 + 5 + UnaryIndexTape.scanTime k [false,true] + (k+1+1)

/-- The first head mark buys the five-row seed. Then each remaining
mark increments once before rewinding the original degree head. -/
theorem first_exact (k : ℕ) (r : Row)
    (hd : r.fixed.degree = ⟨[],List.replicate (k+1) true⟩) :
    execute tick (degreeCost k) (.first r (UnaryIndexTape.start [])) =
      (.size r (UnaryIndexTape.ready [] (UnaryIndexTape.repeatInc k [false,true])),[]) := by
  let z := degree r ⟨[true],List.replicate k true⟩
  have hFirst : tick (.first r (UnaryIndexTape.start [])) = (.count z (UnaryIndexTape.start []),[]) := by
    simp [tick,hd,z,List.replicate_succ]
  have hSeed := work_lift z 5 (UnaryIndexTape.start []) [false,true] rfl (UnaryIndexTape.init_five [])
  have hCount := count_exact k r [true] [false,true]
  have hrw := back_exact (k+1) r [] (UnaryIndexTape.ready [] (UnaryIndexTape.repeatInc k [false,true]))
  have hRest : degree r ⟨[],List.replicate (k+1) true⟩ = r := by
    rw [← hd,degree_same]
  have hOne : execute tick 1 (.first r (UnaryIndexTape.start [])) = (.count z (UnaryIndexTape.start []),[]) := by
    simp [execute,hFirst]
  have hToBack := join (join hOne hSeed) hCount
  rw [← List.replicate_succ'] at hToBack
  simp only [List.append_nil,hRest] at hrw
  exact join hToBack hrw

/-- Two live degree marks cost fourteen rows from normalized admission
and leave the little-endian binary word for three. -/
theorem quadratic_suffix_exact (r : Row)
    (hd : r.fixed.degree = ⟨[],[true,true]⟩) :
    execute tick 14 (.prior (.ready r) (UnaryIndexTape.start [])) =
      (.size r (UnaryIndexTape.ready [] [true,true]),[]) := by
  change execute tick 13 (.first r (UnaryIndexTape.start [])) = _
  exact first_exact 1 r hd


private theorem ready_prior (s : PublicHigherNormalizeRows.State) (r : Row)
    (w : UnaryIndexTape.State) (t : ℕ)
    (H : execute PublicHigherNormalizeRows.tick t s = (.ready r,(execute PublicHigherNormalizeRows.tick t s).2)) :
    ∃ k ≤ t+1, execute tick k (.prior s w) =
      (.first r w,(execute PublicHigherNormalizeRows.tick t s).2) := by
  induction t generalizing s with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq,and_true] at H
    subst s
    exact ⟨1,by omega,rfl⟩
  | succ t ih =>
    cases P : previous s with
    | some z =>
      have E : s = .ready z := by
        cases s <;> simp only [previous,Option.some.injEq,reduceCtorEq] at P
        rw [P]
      subst s
      have O (i : ℕ) : execute PublicHigherNormalizeRows.tick i (.ready z) = (.ready z,[]) := by
        induction i with
        | zero => rfl
        | succ i ih => simp only [execute.eq_2,PublicHigherNormalizeRows.tick,ih,List.nil_append]
      rw [O] at H ⊢
      have hz : z = r := by injection H with H1; exact PublicHigherNormalizeRows.State.ready.inj H1
      subst z
      exact ⟨1,by omega,rfl⟩
    | none =>
      let a := PublicHigherNormalizeRows.tick s
      have J : (execute PublicHigherNormalizeRows.tick t a.1).1 = .ready r := congrArg Prod.fst H
      obtain ⟨k,hk,K⟩ := ih a.1 (Prod.ext J rfl)
      refine ⟨k+1,by omega,?_⟩
      simp only [a] at K
      simp only [execute.eq_2,tick,P,K]

/-- Each paid carry pass can extend its own represented word by at most one cell.
This bound applies to the actual counter witnesses retained below. -/
theorem repeatInc_length_le (k : ℕ) (bs : List Bool) :
    (UnaryIndexTape.repeatInc k bs).length ≤ bs.length+k := by
  have one (w : List Bool) : (UnaryIndexTape.inc w).length ≤ w.length+1 := by
    induction w with
    | nil => decide
    | cons b w ih =>
      cases b <;> simp only [UnaryIndexTape.inc,List.length_cons] <;> omega
  induction k generalizing bs with
  | zero => simp [UnaryIndexTape.repeatInc]
  | succ k ih =>
    have H := ih (UnaryIndexTape.inc bs)
    have J := one bs
    simp only [UnaryIndexTape.repeatInc]
    omega

/-- Join the actual earlier controller at its first ready row. The
literal row is preserved, including all heads, and the fresh counter
held since ingress now contains the binary value of degree plus one,
with a coarse bound on that same live word's occupied extent. -/
theorem from_normalized_extent (s : PublicHigherNormalizeRows.State) (r : Row)
    (out : List Bool) (t k : ℕ)
    (start : ChargedSegment PublicHigherNormalizeRows.tick s (.ready r) out t)
    (hd : r.fixed.degree = ⟨[],List.replicate (k+1) true⟩) :
    ∃ bs, UnaryIndexTape.value bs = k+2 ∧ bs.length ≤ k+2 ∧
      ChargedSegment tick (.prior s (UnaryIndexTape.start [])) (.size r (UnaryIndexTape.ready [] bs)) out (t+6*(k+1)+6) := by
  obtain ⟨i,hi,H⟩ := start
  have H' : execute PublicHigherNormalizeRows.tick i s =
      (.ready r,(execute PublicHigherNormalizeRows.tick i s).2) := by rw [H]
  obtain ⟨j,hj,hRun⟩ := ready_prior s r (UnaryIndexTape.start []) i H'
  rw [H] at hRun
  let bs := UnaryIndexTape.repeatInc k [false,true]
  refine ⟨bs,?_,?_,j + degreeCost k,?_,?_⟩
  · rw [show bs = UnaryIndexTape.repeatInc k [false,true] from rfl, UnaryIndexTape.repeatInc_value]
    change 2 + k = k + 2
    exact Nat.add_comm _ _
  · have B := repeatInc_length_le k [false,true]
    change bs.length ≤ 2+k at B
    omega
  · have hb := UnaryIndexTape.scanTime_exact k [false,true]
    change UnaryIndexTape.scanTime k [false,true] + 2 * UnaryIndexTape.ones bs = 5*k+1+2*1 at hb
    unfold degreeCost
    omega
  · simp only [execute_add,hRun,first_exact k r hd,List.append_nil,bs]

/-- The legacy degree port forgets only the extent of the same word. -/
theorem from_normalized (s : PublicHigherNormalizeRows.State) (r : Row)
    (out : List Bool) (t k : ℕ)
    (start : ChargedSegment PublicHigherNormalizeRows.tick s (.ready r) out t)
    (hd : r.fixed.degree = ⟨[],List.replicate (k+1) true⟩) :
    ∃ bs, UnaryIndexTape.value bs = k+2 ∧
      ChargedSegment tick (.prior s (UnaryIndexTape.start [])) (.size r (UnaryIndexTape.ready [] bs)) out (t+6*(k+1)+6) := by
  obtain ⟨bs,V,_,run⟩ := from_normalized_extent s r out t k start hd
  exact ⟨bs,V,run⟩

section Raw

open PublicHigherNormalizeRows (packetResult fixedRaw rowBudget)
open ResultReissue (exponentFold)
variable {p : ℕ} [Fact p.Prime]

def fromRaw (p : ℕ) (src : List Bool) : State :=
  .prior (PublicHigherNormalizeRows.fromRaw p src) (UnaryIndexTape.start [])

/-- This is the live raw higher normalization and its charged degree
measurement. It does not evaluate the cutoff or change either job path. -/
theorem raw_cutoff_degree (pre : List (ZMod p)) (b : ZMod p) (h : 2 ≤ pre.length) (hb : b ≠ 0) :
    ∃ (e : List Bool) (r : Row) (out bs : List Bool),
      exponentFold e 0 = p-2 ∧ e.length = PublicNonmonicPowerIngress.mountedWidth p ∧
      r.fixed = fixedRaw pre b e ∧ r.output = ⟨[],packetResult pre b⟩ ∧
      r.frame.modulus = ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      UnaryIndexTape.value bs = pre.length+1 ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre b).flatten)
        (.size r (UnaryIndexTape.ready [] bs)) out (rowBudget pre b e+6*pre.length+6) := by
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let k := pre.length-1
  have hk : k+1 = pre.length := by dsimp [k]; omega
  obtain ⟨e,l,last,master,out,exp,hl,_,E⟩ := PublicHigherNormalizeRows.raw_normalized pre b h hb
  let r : Row := ⟨l.frame n p last [],master,
    ⟨[],framedWords (PublicHigherLeadingCapture.words pre b)⟩,
    ⟨[],packetResult pre b⟩,fixedRaw pre b e⟩
  have hd : r.fixed.degree = ⟨[],List.replicate (k+1) true⟩ := by
    rw [hk]
    rfl
  have hP : r.frame.modulus = ⟨[],canonicalBits n p⟩ :=
    PublicNonmonicNormalizedLower.liveModulus l n p last []
  obtain ⟨bs,hVal,hRun⟩ := from_normalized _ r out _ k E hd
  refine ⟨e,r,out,bs,exp,hl,rfl,rfl,hP,?_,?_⟩
  · omega
  · rw [hk] at hRun
    exact hRun

end Raw
end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffDegree
