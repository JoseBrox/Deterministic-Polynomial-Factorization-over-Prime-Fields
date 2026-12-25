import FactorizationAlgebra.PublicRecordedCut

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientComplete

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row Fixed)
open PublicRemainderSecond (blank)
open ConductorLiveAccumulation (Layout)
open PublicRecordedCut (mountedWidth recordedPassBudget)
open PublicQuotientLoop (State)
set_option maxHeartbeats 1500000

/-- Proof description of the unchanged physical ports. The workspace,
divisor, positions, and resident quotient are specified separately. -/
structure Ports where
  word : WordHead
  original : PackedHead
  normalized : PackedHead
  fixed : Fixed

structure Cursor (p : Nat) where
  layout : Layout
  pos : Nat
  pre : List (ZMod p)
  top : ZMod p
  q : List (ZMod p)

structure Terminal (p : Nat) where
  layout : Layout
  pos : Nat
  q : List (ZMod p)

section Field

variable {p : Nat} [Fact p.Prime]

def bankRow (C : Ports) (l : Layout) (i : Nat) : Row :=
  ⟨l.frame (mountedWidth p) p i [],C.word,C.original,C.normalized,C.fixed⟩

def bank (cs : List (ZMod p)) : PackedHead := ⟨[],paddedCoefficients cs⟩

def oneWord (p : Nat) [Fact p.Prime] : WordHead :=
  ⟨[],canonicalBits (mountedWidth p) ((1 : ZMod p).val)⟩

def again (C : Ports) (gs : List (ZMod p)) (s : Cursor p) : State :=
  .run (.resume (.divide (.upstream (.ready .again (bankRow (p := p) C s.layout s.pos)
    (bank (gs++[1])) (bank (s.pre++[s.top])) (oneWord p) blank))) (bank s.q))

def done (C : Ports) (gs : List (ZMod p)) (s : Terminal p) : State :=
  .run (.resume (.divide (.done (.zero (bankRow (p := p) C s.layout s.pos)
    (bank (gs++[1])) ⟨[],[]⟩ (oneWord p) blank))) (bank s.q))

def gap (gs : List (ZMod p)) (s : Cursor p) : Nat := s.pre.length-gs.length

/-- A proof-only frontier of the actual bank. The span and lower
zero rows are checked facts, not counters read by the machine. -/
structure Frontier (gs : List (ZMod p)) (F : (ZMod p)[X]) (s : Cursor p) : Prop where
  eligible : gs.length≤s.pre.length
  room : s.pre.length+1≤s.q.length
  nonzero : s.top≠0
  unwritten : ∀ i≤gap gs s, s.q[i]?.getD 0=0
  balance : F=ofDense (gs++[1])*ofDense s.q+ofDense (s.pre++[s.top])

/-- Actual cleaned cancellation boundaries and exact elapsed ticks
between visits. A continuing cut goes to a smaller shifted target,
not to a remounted copy. The stamps are a proof output only. -/
inductive Trace (C : Ports) (gs : List (ZMod p)) :
    Cursor p → Terminal p → List Nat → Prop
  | last {s z n} (run : execute PublicQuotientLoop.tick n (again C gs s)=(done C gs z,[])) :
      Trace C gs s z [n]
  | more {s u z n ns} (drop : gap gs u<gap gs s)
      (run : execute PublicQuotientLoop.tick n (again C gs s)=(again C gs u,[]))
      (rest : Trace C gs u z ns) : Trace C gs s z (n::ns)

theorem Trace.execution {C : Ports} {gs : List (ZMod p)} {s : Cursor p} {z : Terminal p}
    {stamps : List Nat} (T : Trace C gs s z stamps) :
    execute PublicQuotientLoop.tick stamps.sum (again C gs s)=(done C gs z,[]) := by
  induction T with
  | last run => simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using run
  | more _ run _ ih =>
    simp only [List.sum_cons,execute_add,run,ih,List.nil_append]

theorem Trace.cut_bound {C : Ports} {gs : List (ZMod p)} {s : Cursor p} {z : Terminal p}
    {stamps : List Nat} (T : Trace C gs s z stamps) :
    0<stamps.length ∧ stamps.length≤gap gs s+1 := by
  induction T with
  | last _ => simp
  | more drop _ _ ih => simp only [List.length_cons]; omega

private theorem top_degree (xs : List (ZMod p)) (a : ZMod p) (ha : a≠0) :
    (ofDense (xs++[a])).natDegree=xs.length := by
  rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept xs a ha)]
  simp

/-- Outside its unique target a resident write leaves every higher
cell untouched, including any padding beyond the divisor span. -/
theorem later_unchanged (pre tail : List (ZMod p)) (a : ZMod p) (i : Nat)
    (h : pre.length < i) : (pre++a::tail)[i]? = (pre++0::tail)[i]? := by
  rw [List.getElem?_append_right (Nat.le_of_lt h),List.getElem?_append_right (Nat.le_of_lt h)]
  have K : 0 < i - pre.length := by omega
  have E : i - pre.length = (i - pre.length - 1) + 1 := by omega
  rw [E]
  rfl

/-- Generate the entire resident exact-divisible suffix using the
original controller. No list of supplied cuts, stored degree, or
caller-produced modified quotient is required. The theorem returns
the real cut boundaries, unchanged higher lane, and true old zero. -/
theorem complete_bounded {C : Ports} {gs : List (ZMod p)} {s : Cursor p}
    {F : (ZMod p)[X]} {hist : List Bool}
    (hg : gs≠[]) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (exactInput : ofDense (gs++[1]) ∣ F) (auth : Frontier gs F s)
    (N : Nat) (span : s.q.length≤N) :
    ∃ (z : Terminal p) (stamps : List Nat),
      Trace C gs s z stamps ∧ (∀ t∈stamps, t≤recordedPassBudget p N) ∧ z.q.length=s.q.length ∧
      (∀ i, gap gs s < i → z.q[i]? = s.q[i]?) ∧ F=ofDense (gs++[1])*ofDense z.q := by
  suffices H : ∀ k (s : Cursor p), gap gs s < k → Frontier gs F s → s.q.length≤N →
      ∃ (z : Terminal p) (stamps : List Nat), Trace C gs s z stamps ∧ (∀ t∈stamps, t≤recordedPassBudget p N) ∧ z.q.length=s.q.length ∧
        (∀ i, gap gs s < i → z.q[i]? = s.q[i]?) ∧ F=ofDense (gs++[1])*ofDense z.q from
    H (gap gs s+1) s (Nat.lt_succ_self _) auth span
  intro k
  induction k with
  | zero => intro s h; omega
  | succ k ih =>
    intro s measure front qSpan
    let j := gap gs s
    let lo := s.pre.take j
    let hi := s.pre.drop j
    have splitR : lo++hi=s.pre := List.take_append_drop _ _
    have allowed := front.eligible
    have window : j+gs.length=s.pre.length := by dsimp [j,gap]; omega
    have loLen : lo.length=j := by
      have L : j≤s.pre.length := by omega
      simp [lo,Nat.min_eq_left L]
    have hiLen : hi.length=gs.length := by
      simp only [hi,List.length_drop]
      omega
    have span : j+1+gs.length≤s.q.length := by
      have := front.room
      omega
    obtain ⟨before,over,after,oldQ,preLen,overLen⟩ :=
      PublicRecordedCut.split_zero_slot s.q j gs.length span (front.unwritten j (Nat.le_refl _))
    let newQ := before++s.top::(over++after)
    have size : newQ.length=s.q.length := by
      rw [oldQ]
      simp only [newQ,List.length_append,List.length_cons]
    have high : ∀ i, j < i → newQ[i]? = s.q[i]? := by
      intro i h
      rw [oldQ]
      exact later_unchanged before (over++after) s.top i (by rwa [preLen])
    have previous : F=ofDense (gs++[1])*ofDense (before++0::(over++after))+
        ofDense (lo++(hi++[s.top])) := by
      simpa only [List.append_assoc,oldQ,← splitR] using front.balance
    have remSpan : (lo++(hi++[s.top])).length≤N := by
      have L := front.room.trans qSpan
      rw [← List.append_assoc,splitR]
      simpa only [List.length_append,List.length_cons,List.length_nil] using L
    obtain ⟨bal,drop,l,pos,z,physical,decision⟩ :=
      PublicRecordedCut.recorded_again_cut_bounded s.layout s.pos C.word C.fixed C.original C.normalized hist
        lo hi gs before over after s.top hg front.nonzero hiLen spent
        (loLen.trans preLen.symm) (hiLen.trans overLen.symm) F exactInput previous N remSpan
    let residue := ofDense (PublicRemainderSecond.secondCoeffs lo (hi++[s.top]) (gs++[1]) 1 s.top)
    change F=ofDense (gs++[1])*ofDense newQ+residue at bal
    have start : lo++(hi++[s.top])=s.pre++[s.top] := by
      rw [← List.append_assoc,splitR]
    obtain ⟨elapsed,elapsedCap,run⟩ := physical
    rcases decision with ⟨Z,E⟩ | ⟨pref,a,ha,A,hiDegree,E⟩
    · let u : Terminal p := ⟨l,pos,newQ⟩
      change residue=0 at Z
      rw [Z,add_zero] at bal
      refine ⟨u,[elapsed],.last ?_,?_,size,high,bal⟩
      · simpa only [E,again,done,bankRow,oneWord,bank,oldQ,start,u,newQ] using run
      · intro t h
        rw [List.mem_singleton.mp h]
        exact elapsedCap
    · let u : Cursor p := ⟨l,pos,pref,a,newQ⟩
      have oldDeg : (ofDense (lo++(hi++[s.top]))).natDegree=s.pre.length := by
        rw [← List.append_assoc,splitR,top_degree _ _ front.nonzero]
      have newDeg : (ofDense (pref++[a])).natDegree=pref.length := top_degree _ _ ha
      have gDeg : (ofDense (gs++[1])).natDegree=gs.length := top_degree _ _ one_ne_zero
      change residue=ofDense (pref++[a]) at A
      change residue.natDegree<(ofDense (lo++(hi++[s.top]))).natDegree at drop
      change (ofDense (gs++[1])).natDegree≤residue.natDegree at hiDegree
      rw [A,newDeg,oldDeg] at drop
      rw [A,newDeg,gDeg] at hiDegree
      have lower : gap gs u<j := by dsimp [gap,u,j]; omega
      have uh : gap gs u<k := by change j<k+1 at measure; omega
      have keep : ∀ i≤gap gs u, newQ[i]?.getD 0=0 := by
        apply PublicRecordedCut.smaller_shift_zero_prefix before (over++after) s.top (gap gs u)
        · rwa [preLen]
        · intro i h
          rw [← oldQ]
          exact front.unwritten i (by change j≥i; omega)
      have next : Frontier gs F u := by
        refine ⟨hiDegree,?_,ha,keep,?_⟩
        · change pref.length+1≤newQ.length
          rw [size]
          have := front.room
          omega
        · rw [A] at bal
          exact bal
      have nextSpan : u.q.length≤N := by
        change newQ.length≤N
        exact size.le.trans qSpan
      obtain ⟨term,stamps,T,caps,L,P,B⟩ := ih u uh next nextSpan
      refine ⟨term,elapsed::stamps,.more lower ?_ T,?_,L.trans size,?_,B⟩
      · simpa only [E,again,bankRow,oneWord,bank,oldQ,start,u,newQ] using run
      · intro t h
        rcases List.mem_cons.mp h with E | H
        · exact E.symm ▸ elapsedCap
        · exact caps t H
      · intro i H
        exact (P i (by omega)).trans (high i H)

/-- Generate the entire resident exact-divisible suffix using the
original controller. No list of supplied cuts, stored degree, or
caller-produced modified quotient is required. The theorem returns
the real cut boundaries, unchanged higher lane, and true old zero. -/
theorem complete {C : Ports} {gs : List (ZMod p)} {s : Cursor p}
    {F : (ZMod p)[X]} {hist : List Bool}
    (hg : gs≠[]) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (exactInput : ofDense (gs++[1]) ∣ F) (auth : Frontier gs F s) :
    ∃ (z : Terminal p) (stamps : List Nat),
      Trace C gs s z stamps ∧ z.q.length=s.q.length ∧
      (∀ i, gap gs s < i → z.q[i]? = s.q[i]?) ∧ F=ofDense (gs++[1])*ofDense z.q := by
  obtain ⟨z,stamps,T,_,L,P,B⟩ := complete_bounded hg spent exactInput auth s.q.length (Nat.le_refl _)
  exact ⟨z,stamps,T,L,P,B⟩

/-- Saved physical ports on the terminal trim; only the q lane is
erased and rewound. The exhausted original residue stays blank. -/
def saved (C : Ports) (gs : List (ZMod p)) (z : Terminal p) : PublicQuotientTerminal.Saved :=
  ⟨bankRow (p := p) C z.layout z.pos,bank (gs++[1]),⟨[],[]⟩,oneWord p,blank⟩

/-- Two original exit switches, one trim admission and one terminal
ready switch, plus the charged in-place trim over the resident lane. -/
def terminalBudget (p records : Nat) : Nat :=
  let w := mountedWidth p
  let L := records*(w+1)
  4+PublicHigherDerivativeTrim.trimCost w L L records

/-- Sufficient generic fuel from a clean resident admission. This is
a reference-controller budget; it excludes earlier ingress phases. -/
def controllerBudget (p records : Nat) : Nat :=
  records*recordedPassBudget p records+terminalBudget p records

/-- A real zero reached by the resident driver takes the two actual
exit switches, then the original in-place terminal trim. The
quotient is read from that same fixed lane's canonical cells. -/
theorem finish_bounded {C : Ports} {gs : List (ZMod p)} {z : Terminal p}
    {F : (ZMod p)[X]} (Fmonic : F.Monic)
    (balance : F=ofDense (gs++[1])*ofDense z.q) (N : Nat) (span : z.q.length≤N) :
    ∃ (cs : List (ZMod p)) (t : Nat), t≤terminalBudget p N ∧
      execute PublicQuotientLoop.tick t (done C gs z)=(.emit (.ready (saved C gs z) (bank cs)),[]) ∧
      CanonicalDense cs ∧
      readCoeffsAt (mountedWidth p) cs.length (bank cs).rest=some (cs,[]) ∧
      ofDense cs=F /ₘ ofDense (gs++[1]) ∧ (ofDense cs).Monic ∧ F %ₘ ofDense (gs++[1])=0 := by
  let G := ofDense (gs++[1])
  have Qnz : ofDense z.q≠0 := by
    intro N
    exact Fmonic.ne_zero (by simpa only [N,mul_zero] using balance)
  obtain ⟨pre,a,k,ha,rows⟩ := PublicHigherDerivativeTrim.highestNonzero z.q Qnz
  let O := saved C gs z
  let w := PublicRemainderSettle.State.zero O.row O.g O.x O.b O.work
  let S : State := .run (.settled w (bank z.q))
  have exit : execute PublicQuotientLoop.tick 2 (done C gs z)=(S,[]) := rfl
  have H := PublicQuotientLoop.trim_zero O.row O.g O.b O.work pre a ha k
  obtain ⟨t,tCap,E⟩ := H
  have trim : execute PublicQuotientLoop.tick t S=(.emit (.ready O (bank (pre++[a]))),[]) := by
    rw [show S=.run (.settled (.zero O.row O.g ⟨[],[]⟩ O.b O.work) (bank z.q)) from rfl,rows]
    exact E
  have gm : G.Monic := PublicSquarefreeDivision.monic_dense gs
  have B : F=G*ofDense (pre++[a]) := by
    rw [rows,PublicHigherDerivativeTrim.trailing_zeros] at balance
    exact balance
  have W : z.q.length=(pre++[a]).length+k := by
    rw [rows,List.length_append,List.length_replicate]
  have preSpan : pre.length≤N := by
    simp only [List.length_append,List.length_cons,List.length_nil] at W
    omega
  have kSpan : k≤N := by omega
  let L := N*(mountedWidth p+1)
  have packCap (xs : List (ZMod p)) (h : xs.length≤N) :
      (paddedCoefficients xs).length≤L := by
    rw [PublicRecordedCut.paddedSpan]
    exact Nat.mul_le_mul_right _ h
  have full := packCap z.q span
  have earlier := packCap pre preSpan
  have trimLe : PublicHigherDerivativeTrim.trimCost (mountedWidth p)
      (paddedCoefficients z.q).length (paddedCoefficients pre).length k≤
      PublicHigherDerivativeTrim.trimCost (mountedWidth p) L L N := by
    unfold PublicHigherDerivativeTrim.trimCost
    gcongr
  rw [← rows] at tCap
  change t≤1+(PublicHigherDerivativeTrim.trimCost (mountedWidth p)
    (paddedCoefficients z.q).length (paddedCoefficients pre).length k+1) at tCap
  have total : 2+t≤terminalBudget p N := by
    change 2+t≤4+PublicHigherDerivativeTrim.trimCost (mountedWidth p) L L N
    omega
  refine ⟨pre++[a],2+t,total,?_,PublicHigherDerivativeTrim.canonical_kept pre a ha,?_,?_,?_,?_⟩
  · simp only [execute_add,exit,trim,List.nil_append,O]
  · change readCoeffsAt (rawWidth p+1) (pre++[a]).length (paddedCoefficients (pre++[a]))=some (pre++[a],[])
    simpa only [List.append_nil] using readCoeffs_padded (pre++[a]) []
  · change ofDense (pre++[a])=F /ₘ G
    rw [B,mul_divByMonic_cancel_left _ gm]
  · exact gm.of_mul_monic_left (B ▸ Fmonic)
  · exact (modByMonic_eq_zero_iff_dvd gm).mpr ⟨_,B⟩

/-- A real zero reached by the resident driver takes the two actual
exit switches, then the original in-place terminal trim. The
quotient is read from that same fixed lane's canonical cells. -/
theorem finish {C : Ports} {gs : List (ZMod p)} {z : Terminal p}
    {F : (ZMod p)[X]} (Fmonic : F.Monic)
    (balance : F=ofDense (gs++[1])*ofDense z.q) :
    ∃ (cs : List (ZMod p)) (t : Nat),
      execute PublicQuotientLoop.tick t (done C gs z)=(.emit (.ready (saved C gs z) (bank cs)),[]) ∧
      CanonicalDense cs ∧
      readCoeffsAt (mountedWidth p) cs.length (bank cs).rest=some (cs,[]) ∧
      ofDense cs=F /ₘ ofDense (gs++[1]) ∧ (ofDense cs).Monic ∧ F %ₘ ofDense (gs++[1])=0 := by
  obtain ⟨cs,t,_,E,K,R,Q,M,D⟩ := finish_bounded (C := C) Fmonic balance z.q.length (Nat.le_refl _)
  exact ⟨cs,t,E,K,R,Q,M,D⟩

/-- From the actual authenticated resident admission through a staged
finite run, genuine zero and canonical monic output. The numeral
budget is only a count of cancellations; elapsed ticks are the sum
of their actual segments and the separate two-switch/trim suffix. -/
theorem complete_and_emit {C : Ports} {gs fs : List (ZMod p)} {s : Cursor p}
    {hist : List Bool}
    (mountedF : C.normalized=bank fs) (Fmonic : (ofDense fs).Monic)
    (hg : gs≠[]) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (exactInput : ofDense (gs++[1]) ∣ ofDense fs) (auth : Frontier gs (ofDense fs) s) :
    ∃ (z : Terminal p) (stamps : List Nat) (cs : List (ZMod p)) (t : Nat),
      Trace C gs s z stamps ∧ 0<stamps.length ∧ stamps.length≤gap gs s+1 ∧
      z.q.length=s.q.length ∧ (∀ i, gap gs s < i → z.q[i]? = s.q[i]?) ∧
      execute PublicQuotientLoop.tick (stamps.sum+t) (again C gs s)=
        (.emit (.ready (saved C gs z) (bank cs)),[]) ∧
      (saved C gs z).row.output=bank fs ∧
      CanonicalDense cs ∧ readCoeffsAt (mountedWidth p) cs.length (bank cs).rest=some (cs,[]) ∧
      ofDense cs=ofDense fs /ₘ ofDense (gs++[1]) ∧ (ofDense cs).Monic ∧ ofDense fs %ₘ ofDense (gs++[1])=0 := by
  obtain ⟨z,stamps,T,L,P,B⟩ := complete hg spent exactInput auth
  obtain ⟨cs,t,Z,K,R,Q,M,D⟩ := finish (C := C) Fmonic B
  exact ⟨z,stamps,cs,t,T,T.cut_bound.1,T.cut_bound.2,L,P,
    by simp only [execute_add,T.execution,Z,List.nil_append],
    mountedF,K,R,Q,M,D⟩

private theorem stamp_sum_le (stamps : List Nat) (cap : Nat)
    (H : ∀ t∈stamps, t≤cap) : stamps.sum≤stamps.length*cap := by
  induction stamps with
  | nil => simp
  | cons t ts ih =>
    have tCap := H t (List.mem_cons.mpr (Or.inl rfl))
    have sumCap := ih (fun n h => H n (List.mem_cons.mpr (Or.inr h)))
    simpa only [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add tCap sumCap

private theorem ready_ticks (o : PublicQuotientTerminal.Saved) (q : PackedHead) (n : Nat) :
    execute PublicQuotientLoop.tick n (.emit (.ready o q))=(.emit (.ready o q),[]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have H : PublicQuotientLoop.tick (.emit (.ready o q))=(.emit (.ready o q),[]) := rfl
    simp only [execute.eq_2,H,ih,List.nil_append]

/-- Already-admitted exact resident quotient with a uniform physical
clock. Every recorded stamp is charged, the stopped bank is the
original canonical output, and only the final ready state is padded
to the sufficient uniform budget. No budget or degree is stored by
the runtime. -/
theorem complete_and_emit_parked_bounded {C : Ports} {gs : List (ZMod p)} {F : (ZMod p)[X]} {s : Cursor p}
    {hist : List Bool}
    (Fmonic : F.Monic)
    (hg : gs≠[]) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (exactInput : ofDense (gs++[1]) ∣ F) (auth : Frontier gs (F) s) :
    let N := s.q.length
    ∃ (z : Terminal p) (stamps : List Nat) (cs : List (ZMod p)) (t : Nat),
      Trace C gs s z stamps ∧ (∀ u∈stamps, u≤recordedPassBudget p N) ∧
      t≤terminalBudget p N ∧ stamps.length≤gap gs s+1 ∧
      stamps.sum+t≤(gap gs s+1)*recordedPassBudget p N+terminalBudget p N ∧
      (gap gs s+1)*recordedPassBudget p N+terminalBudget p N≤controllerBudget p N ∧
      z.q.length=s.q.length ∧ (∀ i, gap gs s < i → z.q[i]? = s.q[i]?) ∧
      execute PublicQuotientLoop.tick (stamps.sum+t) (again C gs s)=
        (.emit (.ready (saved C gs z) (bank cs)),[]) ∧
      execute PublicQuotientLoop.tick (controllerBudget p N) (again C gs s)=
        (.emit (.ready (saved C gs z) (bank cs)),[]) ∧
      (saved C gs z).row.output=C.normalized ∧
      CanonicalDense cs ∧ readCoeffsAt (mountedWidth p) cs.length (bank cs).rest=some (cs,[]) ∧
      ofDense cs=F /ₘ ofDense (gs++[1]) ∧ (ofDense cs).Monic ∧ F %ₘ ofDense (gs++[1])=0 := by
  dsimp only
  let N := s.q.length
  obtain ⟨z,stamps,T,caps,L,P,B⟩ := complete_bounded hg spent exactInput auth N (Nat.le_refl _)
  obtain ⟨cs,t,tCap,Z,K,R,Q,M,D⟩ := finish_bounded (C := C) Fmonic B N L.le
  have cutBound := T.cut_bound.2
  have allCuts : stamps.sum≤(gap gs s+1)*recordedPassBudget p N :=
    (stamp_sum_le _ _ caps).trans (Nat.mul_le_mul_right _ cutBound)
  have sharp := Nat.add_le_add allCuts tCap
  have enoughRows : gap gs s+1≤N := by
    have H := auth.room
    simp only [gap,N]
    omega
  have uniform : (gap gs s+1)*recordedPassBudget p N+terminalBudget p N≤controllerBudget p N :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ enoughRows) _
  have E : execute PublicQuotientLoop.tick (stamps.sum+t) (again C gs s)=
      (.emit (.ready (saved C gs z) (bank cs)),[]) := by
    simp only [execute_add,T.execution,Z,List.nil_append]
  have H := sharp.trans uniform
  have full : execute PublicQuotientLoop.tick (controllerBudget p N) (again C gs s)=
      (.emit (.ready (saved C gs z) (bank cs)),[]) := by
    have U := Nat.add_sub_of_le H
    rw [← U]
    simp only [execute_add,E,ready_ticks,List.nil_append]
  exact ⟨z,stamps,cs,t,T,caps,tCap,cutBound,sharp,uniform,L,P,E,full,rfl,K,R,Q,M,D⟩

theorem complete_and_emit_bounded {C : Ports} {gs fs : List (ZMod p)} {s : Cursor p}
    {hist : List Bool}
    (mountedF : C.normalized=bank fs) (Fmonic : (ofDense fs).Monic)
    (hg : gs≠[]) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (exactInput : ofDense (gs++[1]) ∣ ofDense fs) (auth : Frontier gs (ofDense fs) s) :
    let N := s.q.length
    ∃ (z : Terminal p) (stamps : List Nat) (cs : List (ZMod p)) (t : Nat),
      Trace C gs s z stamps ∧ (∀ u∈stamps, u≤recordedPassBudget p N) ∧
      t≤terminalBudget p N ∧ stamps.length≤gap gs s+1 ∧
      stamps.sum+t≤(gap gs s+1)*recordedPassBudget p N+terminalBudget p N ∧
      (gap gs s+1)*recordedPassBudget p N+terminalBudget p N≤controllerBudget p N ∧
      z.q.length=s.q.length ∧ (∀ i, gap gs s < i → z.q[i]? = s.q[i]?) ∧
      execute PublicQuotientLoop.tick (stamps.sum+t) (again C gs s)=
        (.emit (.ready (saved C gs z) (bank cs)),[]) ∧
      execute PublicQuotientLoop.tick (controllerBudget p N) (again C gs s)=
        (.emit (.ready (saved C gs z) (bank cs)),[]) ∧
      (saved C gs z).row.output=bank fs ∧
      CanonicalDense cs ∧ readCoeffsAt (mountedWidth p) cs.length (bank cs).rest=some (cs,[]) ∧
      ofDense cs=ofDense fs /ₘ ofDense (gs++[1]) ∧ (ofDense cs).Monic ∧ ofDense fs %ₘ ofDense (gs++[1])=0 := by
  obtain ⟨z,stamps,cs,t,T,caps,tCap,cutBound,sharp,uniform,L,P,E,full,park,K,R,Q,M,D⟩ :=
    complete_and_emit_parked_bounded Fmonic hg spent exactInput auth
  exact ⟨z,stamps,cs,t,T,caps,tCap,cutBound,sharp,uniform,L,P,E,full,park.trans mountedF,K,R,Q,M,D⟩

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientComplete
