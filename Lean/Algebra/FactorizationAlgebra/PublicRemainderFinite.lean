import FactorizationAlgebra.PublicRemainderCycle

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderFinite

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row Fixed)
open PublicRemainderSecond (blank secondCoeffs secondCost)
open PublicRemainderCycle (State mountedWidth cutCost)
open ConductorLiveAccumulation (Layout)
open PublicRemainderDecision (finishCost zeroCostTotal)

set_option maxHeartbeats 1500000

/-- Count actual composable cancellation cuts. Each nonempty cut
starts on the physical continue inlet with all extra lanes blank.
The common cap bounds the measured transitions of each such cut. -/
inductive Cuts (cap : Nat) : Nat → State → State → Prop
  | nil (s : State) : Cuts cap 0 s s
  | cons {r : Row} {g x : PackedHead} {b : WordHead} {mid z : State} {k : Nat}
      (front : ChargedSegment PublicRemainderCycle.tick (.upstream (.ready .again r g x b blank)) mid [] cap)
      (rest : Cuts cap k mid z) :
      Cuts cap (k+1) (.upstream (.ready .again r g x b blank)) z

theorem Cuts.executed {cap k : Nat} {s z : State} (C : Cuts cap k s z) :
    ChargedSegment PublicRemainderCycle.tick s z [] (k*cap) := by
  induction C with
  | nil s => exact ⟨0,Nat.zero_le _,rfl⟩
  | cons front _ ih =>
    simpa only [Nat.succ_mul,Nat.add_comm,List.nil_append] using front.join ih

private theorem enlarge {s z : State} {n m : Nat} (S : ChargedSegment PublicRemainderCycle.tick s z [] n)
    (L : n≤m) : ChargedSegment PublicRemainderCycle.tick s z [] m := by
  obtain ⟨k,h,E⟩ := S
  exact ⟨k,h.trans L,E⟩

/-- An actually halted state can consume unused proof fuel. Intermediate
continue states are deliberately not padded in the induction. -/
theorem done_execute (z : PublicRemainderSettle.State) (n : Nat) :
    execute PublicRemainderCycle.tick n (.done z)=(.done z,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,PublicRemainderCycle.tick,ih,List.nil_append]

theorem enough_execute {s : State} {z : PublicRemainderSettle.State} {cap n : Nat}
    (H : ChargedSegment PublicRemainderCycle.tick s (.done z) [] cap) (large : cap≤n) :
    execute PublicRemainderCycle.tick n s=(.done z,[]) := by
  obtain ⟨k,h,E⟩ := H
  have K : k≤n := h.trans large
  rw [← Nat.add_sub_of_le K]
  simp only [execute_add,E,done_execute,List.nil_append]

section Field

variable {p : Nat} [Fact p.Prime]

def passBudget (p records : Nat) : Nat :=
  let w := mountedWidth p
  let L := records*(w+1)
  cutCost w L L records records L L w +
    max (zeroCostTotal p records) (finishCost p records L records L L)

private theorem paddedLength (xs : List (ZMod p)) :
    (paddedCoefficients xs).length=xs.length*(mountedWidth p+1) := by
  induction xs with
  | nil => simp [paddedCoefficients,framedWords]
  | cons a xs ih =>
    change (packet (rawWord a++[false])++paddedCoefficients xs).length=_
    rw [PublicNonmonicPowerIngress.padded_word]
    change (packet (canonicalBits (mountedWidth p) a.val)++paddedCoefficients xs).length=_
    simp only [List.length_append,packet,List.length_map,canonicalBits_length,List.length_cons,
      List.length_nil,ih,Nat.succ_mul]
    omega

theorem paddedSpan (xs : List (ZMod p)) :
    (paddedCoefficients xs).length=xs.length*(mountedWidth p+1) := paddedLength xs

/-- The authenticated physical span determines the record bound used
by the proof; no external host degree is required. -/
theorem span_records (xs : List (ZMod p)) :
    (paddedCoefficients xs).length/(mountedWidth p+1)=xs.length := by
  rw [paddedLength]
  exact Nat.mul_div_cancel _ (Nat.succ_pos _)

private theorem packedCap (xs : List (ZMod p)) (N : Nat) (H : xs.length≤N) :
    (paddedCoefficients xs).length≤N*(mountedWidth p+1) := by
  rw [paddedLength]
  exact Nat.mul_le_mul_right _ H

private theorem cut_le (w x g a b earlier tmp coef L N : Nat)
    (hx : x≤L) (hg : g≤L) (ha : a≤N) (hb : b≤N) (he : earlier≤L)
    (ht : tmp≤L) (hc : coef≤w) :
    cutCost w x g a b earlier tmp coef ≤ cutCost w L L N N L L w := by
  unfold cutCost secondCost PublicHigherLeadingCapture.cost PublicRemainderCancel.cancelCost
    PublicRemainderCancel.alignCost PublicRemainderSecond.copyCost PublicRemainderSettle.cleanupCost PublicRemainderSettle.wipeCost
  gcongr

private theorem zero_le (p n N : Nat) (hn : n≤N) :
    zeroCostTotal p n≤zeroCostTotal p N := by
  unfold zeroCostTotal PublicRemainderDecision.admitCost PublicRemainderDecision.checkCost
  gcongr

private theorem finish_le (p n l k x g N L : Nat) (hn : n≤N) (hl : l≤L)
    (hk : k≤N) (hx : x≤L) (hg : g≤L) :
    finishCost p n l k x g≤finishCost p N L N L L := by
  unfold finishCost PublicRemainderDecision.admitCost PublicRemainderDecision.checkCost
    PublicRemainderDecision.tailCost PublicRemainderDecision.compareCost
  gcongr

/-- Numeric envelope for the old cancellation prefix and cleanup. Other
controllers reusing the physical phases need not replay the old driver. -/
theorem cut_cost_le_span (w x g a b earlier tmp coef L N : Nat)
    (hx : x≤L) (hg : g≤L) (ha : a≤N) (hb : b≤N) (he : earlier≤L)
    (ht : tmp≤L) (hc : coef≤w) :
    cutCost w x g a b earlier tmp coef ≤ cutCost w L L N N L L w :=
  cut_le w x g a b earlier tmp coef L N hx hg ha hb he ht hc

theorem zero_cost_le_span (p n N L : Nat) (hn : n≤N) :
    zeroCostTotal p n≤max (zeroCostTotal p N) (finishCost p N L N L L) :=
  (zero_le p n N hn).trans (Nat.le_max_left _ _)

theorem finish_cost_le_span (p n l k x g N L : Nat) (hn : n≤N) (hl : l≤L)
    (hk : k≤N) (hx : x≤L) (hg : g≤L) :
    finishCost p n l k x g≤max (zeroCostTotal p N) (finishCost p N L N L L) :=
  (finish_le p n l k x g N L hn hl hk hx hg).trans (Nat.le_max_right _ _)

/-- A larger coefficient-span envelope increases the old physical
cut budget. This does not change or pad any active cancellation. -/
theorem passBudget_mono (p : Nat) {r N : Nat} (h : r≤N) : passBudget p r≤passBudget p N := by
  let w := mountedWidth p
  let x := r*(w+1)
  let L := N*(w+1)
  have H : x≤L := Nat.mul_le_mul_right _ h
  change cutCost w x x r r x x w+max (zeroCostTotal p r) (finishCost p r x r x x)≤
    cutCost w L L N N L L w+max (zeroCostTotal p N) (finishCost p N L N L L)
  apply Nat.add_le_add (cut_cost_le_span w x x r r x x w L N H H h h H H (Nat.le_refl _))
  exact max_le_iff.mpr ⟨zero_cost_le_span p r N L h,finish_cost_le_span p r x r x x N L h H h H H⟩

private theorem pseudoLength (low hi gs : List (ZMod p)) (b c : ZMod p) (L : hi.length=gs.length) :
    (secondCoeffs low (hi++[c]) (gs++[b]) b c).length=(low++(hi++[c])).length := by
  simp [secondCoeffs,PublicRemainderCancel.crossCoeffs,L]

private theorem frontSize (low hi : List (ZMod p)) (c : ZMod p) (nc : c≠0) :
    (ofDense (low++(hi++[c]))).natDegree=low.length+hi.length := by
  rw [← List.append_assoc,ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept (low++hi) c nc)]
  simp

private theorem divisorSize (gs : List (ZMod p)) (b : ZMod p) (nb : b≠0) :
    (ofDense (gs++[b])).natDegree=gs.length := by
  rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept gs b nb)]
  simp

private theorem keptSize (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) :
    (ofDense (pre++[a])).natDegree=pre.length := divisorSize pre a ha

/-- Proof-only view of the literal halted original-bank result.
Zero has an actually cleared tape; nonzero has a canonical parser
receipt for the same rewound tape. -/
def Terminal (r : Row) (g : PackedHead) (b : WordHead)
    (P : (ZMod p)[X]) (z : State) : Prop :=
  (P=0 ∧ z=.done (.zero r g ⟨[],[]⟩ b blank)) ∨
    (P≠0 ∧ ∃ (pre : List (ZMod p)) (a : ZMod p), a≠0 ∧
      z=.done (.ready .smaller r g ⟨[],paddedCoefficients (pre++[a])⟩ b blank) ∧
      readPadded (paddedCoefficients (pre++[a]))=some (pre.length,P))

theorem Terminal.halts {r : Row} {g : PackedHead} {b : WordHead} {P : (ZMod p)[X]}
    {z : State} (S : Terminal r g b P z) : ∃ t, z=.done t := by
  rcases S with ⟨_,rfl⟩ | ⟨_,pre,a,_,rfl,_⟩
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

private theorem scaled_one (R G P : (ZMod p)[X]) (b c : ZMod p) (j : Nat)
    (E : P=R*C b-X^j*(G*C c)) : G ∣ R*C b-P := by
  rw [E,sub_sub_cancel]
  exact dvd_mul_of_dvd_right (dvd_mul_right G (C c)) (X^j)

private theorem scaled_join (R G P Q : (ZMod p)[X]) (b : ZMod p) (k : Nat)
    (E : G ∣ R*C b-P) (H : G ∣ P*C (b^k)-Q) : G ∣ R*C (b^(k+1))-Q := by
  have A := dvd_add (dvd_mul_of_dvd_left E (C (b^k))) H
  have B : (R*C b-P)*C (b^k)+(P*C (b^k)-Q)=R*C (b^(k+1))-Q := by
    rw [pow_succ,C_mul]
    ring
  rwa [B] at A

private theorem lead_kept (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) :
    (ofDense (pre++[a])).leadingCoeff=a := by
  change (pre++[a])[(ofDense (pre++[a])).natDegree]?.getD 0=a
  rw [keptSize pre a ha,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

/-- An arithmetic frame and a proof-only view of its current aligned
packet. The split and degree measure are never passed to the machine. -/
structure Front (p : Nat) where
  layout : Layout
  old : Nat
  low : List (ZMod p)
  hi : List (ZMod p)
  top : ZMod p

def Front.rows (q : Front p) : List (ZMod p) := q.low++(q.hi++[q.top])

def Front.gap (q : Front p) : Nat := q.low.length+1

def Front.inlet (q : Front p) (m : WordHead) (f : Fixed) (orig original g : PackedHead)
    (b : ZMod p) : PublicRemainderSettle.State :=
  .ready .again ⟨q.layout.frame (mountedWidth p) p q.old [],m,orig,original,f⟩
    g ⟨[],paddedCoefficients q.rows⟩ ⟨[],canonicalBits (mountedWidth p) b.val⟩ blank

/-- A proof certificate for a same-divisor run. The modulus, parked
row and authentic divisor stay fixed; the reusable arithmetic layout
is returned. The scalar congruence records the number of cuts and
does not identify the output with the ordinary unscaled remainder. -/
structure Receipt {p : Nat} [Fact p.Prime] (N d : Nat) (s : State)
    (m : WordHead) (f : Fixed) (orig original g : PackedHead)
    (b : ZMod p) (R G : (ZMod p)[X]) where
  layout : Layout
  last : Nat
  cuts : Nat
  value : (ZMod p)[X]
  final : State
  positive : 0<cuts
  count_le : cuts≤d
  trace : Cuts (passBudget p N) cuts s final
  observed : Terminal ⟨layout.frame (mountedWidth p) p last [],m,orig,original,f⟩
    g ⟨[],canonicalBits (mountedWidth p) b.val⟩ value final
  smaller : value.natDegree<G.natDegree
  gcd : normalize (EuclideanDomain.gcd G value)=normalize (EuclideanDomain.gcd R G)
  scaled : G ∣ R*C (b^cuts)-value

theorem Receipt.at_budget {N d : Nat} {s : State} {m : WordHead} {f : Fixed}
    {orig original g : PackedHead} {b : ZMod p} {R G : (ZMod p)[X]}
    (F : Receipt N d s m f orig original g b R G) :
    execute PublicRemainderCycle.tick (d*passBudget p N) s=(F.final,[]) := by
  obtain ⟨z,h⟩ := F.observed.halts
  have E := F.trace.executed
  rw [h] at E ⊢
  exact enough_execute E (Nat.mul_le_mul_right _ F.count_le)

private theorem norm_gcd_comm (R G : (ZMod p)[X]) :
    normalize (EuclideanDomain.gcd R G)=normalize (EuclideanDomain.gcd G R) := by
  apply normalize_eq_normalize
  · exact EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)
  · exact EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _)

private theorem strong_finite (m : WordHead) (f : Fixed) (orig original : PackedHead)
    (hist : List Bool) (hf : f.spentExponent=⟨hist,[]⟩)
    (gs : List (ZMod p)) (b : ZMod p) (hgs : gs≠[]) (nb : b≠0)
    (N d : Nat) :
    ∀ (q : Front p), q.gap=d → q.hi.length=gs.length → q.top≠0 → q.rows.length≤N →
      let g : PackedHead := ⟨[],paddedCoefficients (gs++[b])⟩
      Nonempty (Receipt N d (.upstream (q.inlet m f orig original g b)) m f orig original g b
        (ofDense q.rows) (ofDense (gs++[b]))) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro q hgap L nc size
    let n := mountedWidth p
    let ds := gs++[b]
    let g : PackedHead := ⟨[],paddedCoefficients ds⟩
    let bh : WordHead := ⟨[],canonicalBits n b.val⟩
    let inlet := q.inlet m f orig original g b
    let R := ofDense q.rows
    let G := ofDense ds
    let cs := secondCoeffs q.low (q.hi++[q.top]) ds b q.top
    let P := ofDense cs
    have H : ChargedSegment PublicRemainderSettle.tick inlet inlet [] 0 := ⟨0,Nat.le_refl _,rfl⟩
    obtain ⟨eq,drop,gcd,u,last,output⟩ := PublicRemainderCycle.mounted_cycle inlet q.layout q.old m f
      orig original hist q.low q.hi gs b q.top hgs L nb nc hf [] 0 H
    change P=R*C G.leadingCoeff-X^(R.natDegree-G.natDegree)*(G*C R.leadingCoeff) at eq
    change P.natDegree<R.natDegree at drop
    let rr : Row := ⟨u.frame n p last [],m,orig,original,f⟩
    let B := N*(n+1)
    let K := cutCost n (paddedCoefficients q.rows).length (paddedCoefficients ds).length
      q.rows.length ds.length (paddedCoefficients (q.low++q.hi)).length
      (paddedCoefficients (ds.map (· * q.top))).length (canonicalBits n q.top.val).length
    have pd : 0<d := by rw [← hgap]; simp [Front.gap]
    have hG : G.natDegree=gs.length := divisorSize gs b nb
    have posG : 0<G.natDegree := by rw [hG]; exact List.length_pos_iff.mpr hgs
    have qdeg : R.natDegree=q.low.length+q.hi.length := frontSize q.low q.hi q.top nc
    have cLeading : R.leadingCoeff=q.top := by
      change (ofDense (q.low++(q.hi++[q.top]))).leadingCoeff=q.top
      rw [← List.append_assoc]
      exact lead_kept _ _ nc
    have bLeading : G.leadingCoeff=b := lead_kept gs b nb
    have equiv : G ∣ R*C b-P := by
      apply scaled_one R G P b q.top (R.natDegree-G.natDegree)
      simpa only [bLeading,cLeading] using eq
    have ncs : cs.length=q.rows.length := pseudoLength q.low q.hi gs b q.top L
    have lenG : ds.length≤N := by
      have W : ds.length≤q.rows.length := by
        simp only [ds,Front.rows,List.length_append,List.length_cons,List.length_nil,L]
        omega
      exact W.trans size
    have lenPrior : (q.low++q.hi).length≤N := by
      have W : (q.low++q.hi).length≤q.rows.length := by
        simp only [Front.rows,List.length_append,List.length_cons,List.length_nil]
        omega
      exact W.trans size
    have tmpLen : (ds.map (· * q.top)).length≤N := by simpa only [List.length_map] using lenG
    have cost : K≤cutCost n B B N N B B n :=
      cut_le n _ _ _ _ _ _ _ B N (packedCap q.rows N size) (packedCap ds N lenG)
        size lenG (packedCap _ N lenPrior) (packedCap _ N tmpLen) (by rw [canonicalBits_length])
    have csBound : cs.length≤N := ncs.le.trans size
    rcases output with ⟨zero,S⟩ | ⟨nz,pre,a,k,ha,rows,S,read,next⟩
    · let z : State := .done (.zero rr g ⟨[],[]⟩ bh blank)
      have V : ChargedSegment PublicRemainderCycle.tick (.upstream inlet) z [] (K+zeroCostTotal p cs.length) := by
        rw [Nat.zero_add] at S
        exact S
      have C : K+zeroCostTotal p cs.length≤passBudget p N := by
        apply Nat.add_le_add cost
        exact (zero_le p _ _ csBound).trans (Nat.le_max_left _ _)
      have trace : Cuts (passBudget p N) 1 (.upstream inlet) z := .cons (enlarge V C) (.nil z)
      have Z : P=0 := zero
      have smaller : P.natDegree<G.natDegree := by rw [Z,natDegree_zero]; exact posG
      exact ⟨⟨u,last,1,P,z,Nat.one_pos,pd,trace,Or.inl ⟨Z,rfl⟩,smaller,gcd,
        by simpa only [pow_one] using equiv⟩⟩
    · change cs=(pre++[a])++List.replicate k 0 at rows
      let x := paddedCoefficients (pre++[a])
      let target : PackedHead := ⟨[],x⟩
      let tag := if P.natDegree<G.natDegree then PublicRemainderDecision.Tag.smaller else .again
      let s' := PublicRemainderCycle.boundary (.ready tag rr g target bh blank)
      have V : ChargedSegment PublicRemainderCycle.tick (.upstream inlet) s' []
          (K+finishCost p cs.length (paddedCoefficients pre).length k x.length (paddedCoefficients ds).length) := by
        rw [Nat.zero_add] at S
        exact S
      have lengths : cs.length=(pre++[a]).length+k := by
        have E : cs=(pre++[a])++List.replicate k 0 := rows
        rw [E,List.length_append,List.length_replicate]
      have xLen : (pre++[a]).length≤N := by omega
      have preLen : pre.length≤N := by
        simp only [List.length_append,List.length_cons,List.length_nil] at xLen
        omega
      have tailLen : k≤N := by omega
      have costFinish : K+finishCost p cs.length (paddedCoefficients pre).length k x.length
          (paddedCoefficients ds).length ≤ passBudget p N := by
        apply Nat.add_le_add cost
        exact (finish_le p _ _ _ _ _ N B csBound (packedCap pre N preLen) tailLen
          (packedCap (pre++[a]) N xLen) (packedCap ds N lenG)).trans (Nat.le_max_right _ _)
      have front := enlarge V costFinish
      by_cases smaller : P.natDegree<G.natDegree
      · have fin : s'=.done (.ready .smaller rr g target bh blank) := by
          simp only [s',tag,ite_eq_left smaller,PublicRemainderCycle.boundary]
        have trace : Cuts (passBudget p N) 1 (.upstream inlet) s' := .cons front (.nil s')
        exact ⟨⟨u,last,1,P,s',Nat.one_pos,pd,trace,Or.inr ⟨nz,pre,a,ha,fin,read⟩,smaller,gcd,
          by simpa only [pow_one] using equiv⟩⟩
      · obtain ⟨low',hi',shape,L'⟩ := next smaller
        let q' : Front p := ⟨u,last,low',hi',a⟩
        have newRows : q'.rows=pre++[a] := by simp [q',Front.rows,shape,List.append_assoc]
        have eqP : P=ofDense q'.rows := by
          rw [newRows]
          change ofDense cs=ofDense (pre++[a])
          rw [rows,PublicHigherDerivativeTrim.trailing_zeros]
        have reallyLower : q'.gap<d := by
          have E : (ofDense q'.rows).natDegree=low'.length+hi'.length := frontSize low' hi' a ha
          rw [eqP,E,qdeg] at drop
          rw [← hgap]
          dsimp [Front.gap,q']
          omega
        have eqNext : s'=.upstream (q'.inlet m f orig original g b) := by
          change PublicRemainderCycle.boundary (.ready tag rr g target bh blank) =
            .upstream (.ready .again rr g ⟨[],paddedCoefficients q'.rows⟩ bh blank)
          rw [newRows]
          simp only [tag,ite_eq_right smaller,PublicRemainderCycle.boundary,target,x]
        obtain ⟨Q⟩ := ih q'.gap reallyLower q' rfl L' ha (by rw [newRows]; exact xLen)
        have nextTrace : Cuts (passBudget p N) Q.cuts s' Q.final := by
          rw [eqNext]
          exact Q.trace
        have cuts : Q.cuts+1≤d := by
          have W := Q.count_le
          omega
        have nextGcd : normalize (EuclideanDomain.gcd G Q.value)=normalize (EuclideanDomain.gcd P G) := by
          rw [eqP]
          exact Q.gcd
        have allGcd : normalize (EuclideanDomain.gcd G Q.value)=normalize (EuclideanDomain.gcd R G) := by
          rw [nextGcd,norm_gcd_comm P G]
          exact gcd
        have Z : G ∣ P*C (b^Q.cuts)-Q.value := by rw [eqP]; exact Q.scaled
        exact ⟨⟨Q.layout,Q.last,Q.cuts+1,Q.value,Q.final,Nat.succ_pos _,cuts,
          .cons front nextTrace,Q.observed,Q.smaller,allGcd,scaled_join R G P Q.value b Q.cuts equiv Z⟩⟩

/-- Finite authenticated positive-degree fixed-divisor machine run.
The input span determines sufficient fuel, not a supplied host
degree or answer. For the actual canonical packet the upper cut
count is at most the allowance dR−dG+1. -/
theorem finite_from_again (m : WordHead) (f : Fixed) (orig original : PackedHead)
    (hist : List Bool) (hf : f.spentExponent=⟨hist,[]⟩)
    (gs : List (ZMod p)) (b : ZMod p) (hgs : gs≠[]) (nb : b≠0)
    (q : Front p) (L : q.hi.length=gs.length) (nc : q.top≠0) :
    let g : PackedHead := ⟨[],paddedCoefficients (gs++[b])⟩
    let R := ofDense q.rows
    let G := ofDense (gs++[b])
    Nonempty (Receipt q.rows.length (R.natDegree-G.natDegree+1)
      (.upstream (q.inlet m f orig original g b)) m f orig original g b R G) := by
  have K : q.gap=(ofDense q.rows).natDegree-(ofDense (gs++[b])).natDegree+1 := by
    rw [show (ofDense q.rows).natDegree=q.low.length+q.hi.length from frontSize _ _ _ nc,
      divisorSize gs b nb]
    dsimp [Front.gap]
    omega
  dsimp only
  rw [← K]
  exact strong_finite m f orig original hist hf gs b hgs nb q.rows.length q.gap q rfl L nc (Nat.le_refl _)

end Field

end PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderFinite
