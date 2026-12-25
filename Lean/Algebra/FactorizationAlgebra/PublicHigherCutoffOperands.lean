import FactorizationAlgebra.PublicHigherCutoffWidth
import FactorizationAlgebra.MountedToomFlatBaseSixBits

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffOperands

open PublicHigherNormalizeRows (Row)
open UnaryIndexTape (cells ready)

inductive CopyPhase where | copy | back | done | bad

structure Copy where
  phase : CopyPhase
  source : UnaryIndexTape.State
  target : BaseBitPair

/-- Only the current source character selects a transition. The left
and right lists implement the head motion, not another head query. -/
def copyTick (s : Copy) : Copy × List Bool :=
  (match s.phase with
  | .copy =>
      match s.source.right with
      | .bit b :: xs => ⟨.copy,{s.source with left := .bit b :: s.source.left, right := xs},
          wordBitMove s.target (wordBitCode b) .right⟩
      | [] => {s with phase := .back}
      | .mark :: _ => {s with phase := .bad}
  | .back =>
      match s.source.right with
      | .mark :: xs => ⟨.done,{s.source with left := .mark :: s.source.left, right := xs},
          wordBitKeep s.target .right⟩
      | _ =>
          let src := s.source
          ⟨.back,⟨src.mode,src.flags,src.left.tail,List.take 1 src.left ++ src.right⟩,
            wordBitKeep s.target .left⟩
  | .done | .bad => s, [])

private def source (p rs : List Bool) : UnaryIndexTape.State :=
  ⟨.ready,[],cells p ++ [.mark],cells rs⟩

private theorem forward (xs p : List Bool) (a : BaseBitPair) (h : WordBitView a ⟨p,[]⟩) :
    ∃ b, execute copyTick (xs.length+1) ⟨.copy,source p xs,a⟩ =
      (⟨.back,source (xs.reverse++p) [],b⟩,[]) ∧
      WordBitView b ⟨xs.reverse++p,[]⟩ := by
  induction xs generalizing p a with
  | nil => exact ⟨a,rfl,h⟩
  | cons x xs ih =>
      let a' := wordBitMove a (wordBitCode x) .right
      have ht : copyTick ⟨.copy,source p (x::xs),a⟩ =
          (⟨.copy,source (x::p) xs,a'⟩,[]) := rfl
      obtain ⟨b,he,hb⟩ := ih (x::p) a' (wordBitView_writeRight a ⟨p,[]⟩ x h)
      refine ⟨b,?_,?_⟩
      · rw [List.length_cons,execute.eq_2,ht]
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append] using he
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hb

private theorem backwards (p rs : List Bool) (a : BaseBitPair) (h : WordBitView a ⟨p,rs⟩) :
    ∃ b, execute copyTick (p.length+2) ⟨.back,source p rs,a⟩ =
      (⟨.done,ready [] (p.reverse++rs),b⟩,[]) ∧
      WordBitView b ⟨[],p.reverse++rs⟩ := by
  induction p generalizing rs a with
  | nil =>
      refine ⟨wordBitKeep (wordBitKeep a .left) .right,?_,?_⟩
      · cases rs <;> rfl
      · simpa only [List.reverse_nil,List.nil_append] using wordBitView_restoreEmpty a rs h
  | cons b p ih =>
      let a' := wordBitKeep a .left
      have ht : copyTick ⟨.back,source (b::p) rs,a⟩ =
          (⟨.back,source p (b::rs),a'⟩,[]) := by cases rs <;> rfl
      obtain ⟨v,hv,V⟩ := ih (b::rs) a' (wordBitView_moveLeft a p rs b h)
      refine ⟨v,?_,?_⟩
      · rw [show (b::p).length+2 = (p.length+2)+1 by rfl,execute.eq_2,ht]
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append] using hv
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using V

/-- The extra left move really reads the original marker. The next
right move puts the ordinary operand and marked source back at bit zero. -/
theorem copy_exact (xs : List Bool) (a : BaseBitPair) (h : WordBitView a ⟨[],[]⟩) :
    ∃ b, execute copyTick ((xs.length+1)+(xs.length+2)) ⟨.copy,ready [] xs,a⟩ =
      (⟨.done,ready [] xs,b⟩,[]) ∧ WordBitView b ⟨[],xs⟩ := by
  obtain ⟨u,hu,V⟩ := forward xs [] a h
  simp only [List.append_nil] at hu V
  obtain ⟨b,hb,W⟩ := backwards xs.reverse [] u V
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at hb W
  refine ⟨b,?_,W⟩
  change execute copyTick _ ⟨.copy,source [] xs,a⟩ = _
  rw [execute_add,hu]
  exact hb

/-- The false digit is present on the occupied track after copying;
it is not confused with an empty operand. -/
theorem copy_occupied_zero (a : BaseBitPair) (h : WordBitView a ⟨[],[]⟩) :
    ∃ b, execute copyTick 5 ⟨.copy,ready [] [false],a⟩ =
      (⟨.done,ready [] [false],b⟩,[]) ∧
      (b false).current = true ∧ (b true).current = false := by
  obtain ⟨b,hb,V⟩ := copy_exact [false] a h
  exact ⟨b,hb,V.current false,V.current true⟩

/-- The four scratch pairs and the continuation store are separate
parked lanes throughout the transfer. -/
structure Work (k : ℕ) where
  pair : Fin 4 → BaseBitPair
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

/-- This only names the six physical pairs, in slot order. No bit
copy or cursor move is performed by this view. -/
def schoolbookSeed {k : ℕ} (a b : BaseBitPair) (w : Work k) : WiredSchoolbookState k (Fin 6) :=
  let pair : Fin 2 → BaseBitPair := fun i => if i.val = 0 then a else b
  let bank : Fin (2+4) → BaseBitPair := Fin.addCases pair w.pair
  ⟨.seed .left,bank,w.stack,w.depth⟩

theorem seed_views {k : ℕ} (a b : BaseBitPair) (w : Work k) (xs ys : List Bool)
    (X : WordBitView a ⟨[],xs⟩) (Y : WordBitView b ⟨[],ys⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    let z := schoolbookSeed a b w
    z.phase = .seed .left ∧
      WordBitView (z.bank 0) ⟨[],xs⟩ ∧ WordBitView (z.bank 1) ⟨[],ys⟩ ∧
      (∀ j : Fin 4, WordBitView (z.bank (Fin.natAdd 2 j)) ⟨[],[]⟩) := by
  refine ⟨rfl,X,Y,fun j => ?_⟩
  simpa only [schoolbookSeed,Fin.addCases_right] using B j

inductive State (k : ℕ) where
  | prior (s : PublicHigherCutoffWidth.State) (a b : BaseBitPair) (w : Work k)
  | left (r : Row) (width : UnaryIndexTape.State) (s : Copy) (b : BaseBitPair) (w : Work k)
  | right (r : Row) (degree : UnaryIndexTape.State) (a : BaseBitPair) (s : Copy) (w : Work k)
  | mounted (r : Row) (degree width : UnaryIndexTape.State) (seed : WiredSchoolbookState k (Fin 6))

private def previous : PublicHigherCutoffWidth.State → Option (Row × UnaryIndexTape.State × UnaryIndexTape.State)
  | .sized r d w => some (r,d,w)
  | _ => none

def tick {k : ℕ} : State k → State k × List Bool
  | .prior s a b w =>
      match previous s with
      | some (r,d,u) => (.left r u ⟨.copy,d,a⟩ b w,[])
      | none =>
          let z := PublicHigherCutoffWidth.tick s
          (.prior z.1 a b w,z.2)
  | .left r u s b w =>
      match s.phase with
      | .done => (.right r s.source s.target ⟨.copy,u,b⟩ w,[])
      | _ => (.left r u (copyTick s).1 b w,[])
  | .right r d a s w =>
      match s.phase with
      | .done => (.mounted r d s.source (schoolbookSeed a s.target w),[])
      | _ => (.right r d a (copyTick s).1 w,[])
  | s@(.mounted _ _ _ _) => (s,[])

private theorem load_lift {k : ℕ} (wrap : Copy → State k) (t : ℕ) (s z : Copy)
    (step : ∀ b, b.phase ≠ .done → tick (wrap b) = (wrap (copyTick b).1,[]))
    (H : execute copyTick t s = (z,[])) :
    ∃ j ≤ t, execute tick j (wrap s) = (wrap z,[]) := by
  induction t generalizing s with
  | zero =>
      have he : s = z := congrArg Prod.fst H
      subst s
      exact ⟨0,Nat.zero_le _,rfl⟩
  | succ t ih =>
      cases P : s.phase with
      | done =>
          have he : copyTick s = (s,[]) := by simp [copyTick,P]
          have hIdle (n : ℕ) : execute copyTick n s = (s,[]) := by
            induction n with
            | zero => rfl
            | succ n ih => simp only [execute.eq_2,he,ih,List.nil_append]
          rw [hIdle] at H
          have E : s = z := congrArg Prod.fst H
          subst s
          exact ⟨0,Nat.zero_le _,rfl⟩
      | _ =>
          have hs : s.phase ≠ .done := by rw [P]; intro q; cases q
          have hnext : execute copyTick t (copyTick s).1 = (z,[]) := by
            rw [execute.eq_2] at H
            exact H
          obtain ⟨j,hj,h⟩ := ih (copyTick s).1 hnext
          refine ⟨j+1,by omega,?_⟩
          simp only [execute.eq_2,step _ hs,h,List.nil_append]

private theorem sized_prior {k : ℕ} (s : PublicHigherCutoffWidth.State)
    (r : Row) (d u : UnaryIndexTape.State) (a b : BaseBitPair) (w : Work k) (t : ℕ)
    (H : execute PublicHigherCutoffWidth.tick t s = (.sized r d u,(execute PublicHigherCutoffWidth.tick t s).2)) :
    ∃ j ≤ t, execute tick j (.prior s a b w) =
      (.prior (.sized r d u) a b w,(execute PublicHigherCutoffWidth.tick t s).2) := by
  induction t generalizing s with
  | zero =>
      simp only [execute.eq_1,Prod.mk.injEq,and_true] at H
      subst s
      exact ⟨0,Nat.zero_le _,rfl⟩
  | succ t ih =>
      cases P : previous s with
      | some z =>
          obtain ⟨r₀,d₀,u₀⟩ := z
          have E : s = .sized r₀ d₀ u₀ := by
            cases s <;> simp only [previous,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at P
            obtain ⟨rfl,rfl,rfl⟩ := P
            rfl
          subst s
          have O (i : ℕ) : execute PublicHigherCutoffWidth.tick i (.sized r₀ d₀ u₀) = (.sized r₀ d₀ u₀,[]) := by
            induction i with
            | zero => rfl
            | succ i ih => simp only [execute.eq_2,PublicHigherCutoffWidth.tick,ih,List.nil_append]
          rw [O] at H ⊢
          obtain ⟨rfl,rfl,rfl⟩ := PublicHigherCutoffWidth.State.sized.inj (congrArg Prod.fst H)
          exact ⟨0,Nat.zero_le _,rfl⟩
      | none =>
          let z := PublicHigherCutoffWidth.tick s
          have J : (execute PublicHigherCutoffWidth.tick t z.1).1 = .sized r d u := congrArg Prod.fst H
          obtain ⟨j,hj,K⟩ := ih z.1 (Prod.ext J rfl)
          refine ⟨j+1,by omega,?_⟩
          simp only [z] at K
          simp only [execute.eq_2,tick,P,K]

private theorem one {k : ℕ} {s z : State k} (H : tick s = (z,[])) :
    ChargedSegment tick s z [] 1 := ⟨1,by decide,by simp [execute,H]⟩

/-- Pay the whole handoff from the actual mounted size counters into
the six-pair unsigned schoolbook entry. The source row and both original
marked counters are unchanged. The four physical work pairs stay blank. -/
theorem sized_to_schoolbook_seed {k : ℕ} (s : PublicHigherCutoffWidth.State)
    (r : Row) (xs ys out : List Bool) (a b : BaseBitPair) (w : Work k) (t : ℕ)
    (H : ChargedSegment PublicHigherCutoffWidth.tick s (.sized r (ready [] xs) (ready [] ys)) out t)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    ∃ z : WiredSchoolbookState k (Fin 6),
      z.phase = .seed .left ∧
      WordBitView (z.bank 0) ⟨[],xs⟩ ∧ WordBitView (z.bank 1) ⟨[],ys⟩ ∧
      (∀ j : Fin 4, WordBitView (z.bank (Fin.natAdd 2 j)) ⟨[],[]⟩) ∧
      z.stack = w.stack ∧ z.depth = w.depth ∧
      ChargedSegment tick (.prior s a b w) (.mounted r (ready [] xs) (ready [] ys) z)
        out (t+(2*(xs.length+ys.length)+9)) := by
  obtain ⟨i,hi,hrun⟩ := H
  have H' : execute PublicHigherCutoffWidth.tick i s =
      (.sized r (ready [] xs) (ready [] ys),(execute PublicHigherCutoffWidth.tick i s).2) := by rw [hrun]
  obtain ⟨j,hj,hPrior⟩ := sized_prior s r (ready [] xs) (ready [] ys) a b w i H'
  rw [hrun] at hPrior
  obtain ⟨A,hA,vA⟩ := copy_exact xs a X
  obtain ⟨D,hD,vD⟩ := copy_exact ys b Y
  obtain ⟨l,hl,L⟩ := load_lift (fun c => State.left r (ready [] ys) c b w) _ _ _
    (by intro c h; cases E : c.phase with
        | done => exact (h E).elim
        | copy | back | bad => simp only [tick,E]) hA
  obtain ⟨m,hm,M⟩ := load_lift (fun c => State.right r (ready [] xs) A c w) _ _ _
    (by intro c h; cases E : c.phase with
        | done => exact (h E).elim
        | copy | back | bad => simp only [tick,E]) hD
  let z := schoolbookSeed A D w
  have e0 := one (s := State.prior (.sized r (ready [] xs) (ready [] ys)) a b w)
    (z := State.left r (ready [] ys) ⟨.copy,ready [] xs,a⟩ b w) rfl
  have e1 := one (s := State.left r (ready [] ys) ⟨.done,ready [] xs,A⟩ b w)
    (z := State.right r (ready [] xs) A ⟨.copy,ready [] ys,b⟩ w) rfl
  have e2 := one (s := State.right r (ready [] xs) A ⟨.done,ready [] ys,D⟩ w)
    (z := State.mounted r (ready [] xs) (ready [] ys) z) rfl
  obtain ⟨phase,hX,hY,hB⟩ := seed_views A D w xs ys vA vD B
  have prior : ChargedSegment tick (.prior s a b w)
      (.prior (.sized r (ready [] xs) (ready [] ys)) a b w) out t := ⟨j,by omega,hPrior⟩
  have left : ChargedSegment tick (.left r (ready [] ys) ⟨.copy,ready [] xs,a⟩ b w)
      (.left r (ready [] ys) ⟨.done,ready [] xs,A⟩ b w) [] (xs.length+1+(xs.length+2)) := ⟨l,hl,L⟩
  have right : ChargedSegment tick (.right r (ready [] xs) A ⟨.copy,ready [] ys,b⟩ w)
      (.right r (ready [] xs) A ⟨.done,ready [] ys,D⟩ w) [] (ys.length+1+(ys.length+2)) := ⟨m,hm,M⟩
  have full := ((((prior.join e0).join left).join e1).join right).join e2
  refine ⟨z,phase,hX,hY,hB,rfl,rfl,?_⟩
  simpa only [List.append_nil,show t+1+(xs.length+1+(xs.length+2))+1+(ys.length+1+(ys.length+2))+1 =
    t+(2*(xs.length+ys.length)+9) by omega] using full

section Raw

open PublicHigherNormalizeRows (packetResult fixedRaw rowBudget)
open ResultReissue (exponentFold)
variable {p k : ℕ} [Fact p.Prime]

def fromRaw (p : ℕ) (src : List Bool) (a b : BaseBitPair) (w : Work k) : State k :=
  .prior (PublicHigherCutoffWidth.fromRaw p src) a b w

/-- On the raw higher branch, the unsigned product's exact seed
contains the previously measured factors. Only blank work is supplied
at ingress; both operand words are built by the charged run. -/
theorem raw_cutoff_operand_seed (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (a b : BaseBitPair) (w : Work k) (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    ∃ (e : List Bool) (r : Row) (out xs ys : List Bool) (z : WiredSchoolbookState k (Fin 6)),
      exponentFold e 0 = p-2 ∧ e.length = PublicNonmonicPowerIngress.mountedWidth p ∧
      r.fixed = fixedRaw pre lead e ∧ r.output = ⟨[],packetResult pre lead⟩ ∧
      r.frame.modulus = ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      UnaryIndexTape.value xs = pre.length+1 ∧
      UnaryIndexTape.value ys = PublicNonmonicPowerIngress.mountedWidth p ∧
      z.phase = .seed .left ∧
      WordBitView (z.bank 0) ⟨[],xs⟩ ∧ WordBitView (z.bank 1) ⟨[],ys⟩ ∧
      (∀ j : Fin 4, WordBitView (z.bank (Fin.natAdd 2 j)) ⟨[],[]⟩) ∧
      z.stack = w.stack ∧ z.depth = w.depth ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre lead).flatten a b w)
        (.mounted r (ready [] xs) (ready [] ys) z) out
        (rowBudget pre lead e+6*pre.length+6+(6*PublicNonmonicPowerIngress.mountedWidth p-1)
          +(2*(xs.length+ys.length)+9)) := by
  obtain ⟨e,r,out,xs,ys,he,hlen,hf,ho,hp,hx,hy,J⟩ :=
    PublicHigherCutoffWidth.raw_cutoff_sizes pre lead h hl
  obtain ⟨z,hPhase,hX,hY,hB,hStack,hDepth,V⟩ :=
    sized_to_schoolbook_seed _ r xs ys out a b w _ J X Y B
  exact ⟨e,r,out,xs,ys,z,he,hlen,hf,ho,hp,hx,hy,hPhase,hX,hY,hB,hStack,hDepth,V⟩

end Raw
end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffOperands
