import FactorizationAlgebra.PublicNonmonicLinearOutput
import PrimeFieldFactorization.SetupSearchTape

/-!
Private, uncompiled candidate, source-audited against
PublicNonmonicLinearOutput dada6bda, SetupSearchTape 94c44275,
SetupInsertTape d3e98b64. Only the native query writer is proposed.
The runtime owns no shadow PackedHead or cache. Its disjoint blank
query lane receives the frame while the same modulus and guide return.
-/

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicPrimeKeyPulse

open PublicNonmonicLinearOutput (PulseMode wordCost)

open PrimeFieldSetupLedger

abbrev Query := PrimeFieldSetupLedger.InsertTape.Tape
abbrev QCell := Option FrontHitTape.Cell

private def mark : QCell := some .mark
private def sep : QCell := some (.data .sep)
private def bit (b : Bool) : QCell := some (.data (.bit b))
private def stamp (ws : List Bool) : List QCell := ws.map bit

structure State where
  mode : PulseMode
  source : WordHead
  guide : List Cell
  query : Query

def tick (s : State) : State × List Bool :=
  let bad := ({s with mode := .bad}, [])
  match s.mode with
  | .done | .bad => (s, [])
  | .first =>
    match s.source.rest, s.query.cur with
    | b::bs, none =>
      (⟨.copy b,s.source.advance b bs,.stop::s.guide,s.query.writeR .mark⟩, [])
    | _, _ => bad
  | .copy pending =>
    match s.source.rest, s.query.cur with
    | b::bs, none =>
      let dst := s.query.writeR (.data (.bit pending))
      (⟨.copy b,s.source.advance b bs,.stop::s.guide,dst⟩, [])
    | [], none =>
      if pending then bad else
        ({s with mode := .back, query := s.query.writeR (.data .sep)}, [])
    | _, _ => bad
  | .back =>
    match s.guide, s.source.past with
    | .stop::gs, b::bs =>
      (⟨.back,⟨bs,b::s.source.rest⟩,gs,s.query.goL⟩, [])
    | [.start], _ => ({s with mode := .done}, [])
    | _, _ => bad

private theorem next {a b : State} (h : tick a = (b, [])) (n : Nat) :
    execute tick (n+1) a = execute tick n b := by
  simp only [execute.eq_2,h,List.nil_append]

private theorem join {a b c : State} {i j : Nat}
    (h : execute tick i a = (b, [])) (g : execute tick j b = (c, [])) :
    execute tick (i+j) a = (c, []) := by
  simp [execute_add,h,g]

/-- The extra stop mark over the output length is the bit pending
in finite control. The authenticated zero is read, not written. -/
private theorem copy_run (w : List Bool) (x : Bool) (ps : List Bool)
    (qs : List QCell) (gs : List Cell) :
    execute tick (w.length+1)
      ⟨.copy x,⟨ps,w++[false]⟩,gs,⟨qs,[]⟩⟩ =
      (⟨.copy false,⟨(w++[false]).reverse++ps,[]⟩,
        List.replicate (w.length+1) .stop++gs,
        ⟨(stamp (x::w)).reverse++qs,[]⟩⟩,[]) := by
  induction w generalizing x ps qs gs with
  | nil => rfl
  | cons y w ih =>
    have E : tick ⟨.copy x,⟨ps,(y::w)++[false]⟩,gs,⟨qs,[]⟩⟩ =
        (⟨.copy y,⟨y::ps,w++[false]⟩,.stop::gs,⟨bit x::qs,[]⟩⟩,[]) := rfl
    rw [show (y::w).length+1 = (w.length+1)+1 from rfl, next E]
    simpa [stamp,List.reverse_cons,List.reverse_append,List.append_assoc,
      List.replicate_succ'] using ih y (y::ps) (bit x::qs) (.stop::gs)

/-- There is one output cell to rewind per guide mark, including
the separator instead of the suppressed input pad. Neither history
past the borrowed width is traversed. -/
private theorem back_run (xs ps rs : List Bool) (left right : List QCell)
    (same : left.length = xs.length) :
    execute tick (xs.length+1)
      ⟨.back,⟨xs++ps,rs⟩,List.replicate xs.length .stop++[.start],
        ⟨left++[mark],right⟩⟩ =
      (⟨.done,⟨ps,xs.reverse++rs⟩,[.start],⟨[mark],left.reverse++right⟩⟩,[]) := by
  induction xs generalizing ps rs left right with
  | nil =>
    have H : left = [] := List.length_eq_zero_iff.mp same
    subst left
    rfl
  | cons x xs ih =>
    cases left with
    | nil => simp at same
    | cons c left =>
      have E :
          tick ⟨.back,⟨(x::xs)++ps,rs⟩,List.replicate (x::xs).length .stop++[.start],
            ⟨(c::left)++[mark],right⟩⟩ =
            (⟨.back,⟨xs++ps,x::rs⟩,List.replicate xs.length .stop++[.start],
              ⟨left++[mark],c::right⟩⟩,[]) := rfl
      rw [show (x::xs).length+1 = (xs.length+1)+1 from rfl,next E]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
        ih ps (x::rs) left (c::right) (Nat.succ.inj same)

private theorem ready_query (w : List Bool) (old : List FrontHitTape.Cell) :
    (SearchTape.ready w [] old).query = ⟨[mark], stamp w++[sep]⟩ := by
  change (⟨[some .mark], (FrontHitTape.cells (FrontHitTape.bits w) ++ [FrontHitTape.Cell.data .sep]).map some⟩ :
    Query) = _
  simp [FrontHitTape.cells,FrontHitTape.bits,stamp,bit,mark,sep,List.map_map,Function.comp_def]

/-- Same clock as the scalar pulse: one first row, one row per
remaining digit including the high pad, one separator row, and one
return row per visited input cell plus final admission. The query
marker is written on the first row and stays just left of the key. -/
theorem native_word (w ps : List Bool) (hw : w ≠ []) (old : List FrontHitTape.Cell) :
    execute tick (wordCost (w.length+1))
      ⟨.first,⟨ps,w++[false]⟩,[.start],⟨[],[]⟩⟩ =
      (⟨.done,⟨ps,w++[false]⟩,[.start],(SearchTape.ready w [] old).query⟩,[]) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons b bs =>
    let w := b::bs
    let src := w++[false]
    let gs := List.replicate src.length Cell.stop++[Cell.start]
    let f := (stamp w).reverse
    let first : State := ⟨.first,⟨ps,src⟩,[.start],⟨[],[]⟩⟩
    let mid : State := ⟨.copy b,⟨b::ps,bs++[false]⟩,[.stop,.start],⟨[mark],[]⟩⟩
    let copied : State := ⟨.copy false,⟨src.reverse++ps,[]⟩,gs,⟨f++[mark],[]⟩⟩
    let backing : State := ⟨.back,⟨src.reverse++ps,[]⟩,gs,⟨sep::(f++[mark]),[]⟩⟩
    have Hlen : src.length = bs.length+2 := by simp [src,w]
    have Hsrc : (bs++[false]).reverse++b::ps = src.reverse++ps := by
      simp [src,w,List.reverse_cons,List.append_assoc]
    have Hg : List.replicate (bs.length+1) Cell.stop++[Cell.stop,Cell.start] = gs := by
      have R : List.replicate src.length Cell.stop =
          List.replicate (bs.length+1) Cell.stop++[Cell.stop] := by
        simpa only [Hlen] using (List.replicate_succ' (n := bs.length+1) (a := Cell.stop))
      simp only [gs,R,List.append_assoc,List.singleton_append]
    have H0 : execute tick 1 first = (mid,[]) := rfl
    have H1 : execute tick (bs.length+1) mid = (copied,[]) := by
      simpa only [mid,copied,Hsrc,Hg,w,f] using copy_run bs b (b::ps) [mark] [.stop,.start]
    have H2 : execute tick 1 copied = (backing,[]) := rfl
    have fit : (sep::f).length = src.reverse.length := by simp [f,stamp,src,w]
    have H3 : execute tick (src.length+1) backing =
        (⟨.done,⟨ps,src⟩,[.start],(SearchTape.ready w [] old).query⟩,[]) := by
      simpa only [backing,gs,f,ready_query,List.length_reverse,List.reverse_reverse,
        List.cons_append,List.reverse_cons,List.append_nil] using
        back_run src.reverse ps [] (sep::f) [] fit
    change execute tick (wordCost (w.length+1)) first = _
    rw [show wordCost (w.length+1) = ((1+(bs.length+1))+1)+(src.length+1) by
      simp only [wordCost,Hlen,w,List.length_cons]; omega]
    exact join (join (join H0 H1) H2) H3

private theorem canonical_range (n x : Nat) :
    canonicalBits n x = (List.range n).map x.testBit := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change low x :: canonicalBits n (x/2) = (List.range (n+1)).map x.testBit
    rw [ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [low,Nat.testBit_zero,Nat.testBit_succ,Function.comp_def]

private theorem width_log2 (p : Nat) [Fact p.Prime] (hp : 2 < p) :
    PrimeFieldFactorization.PublicFactorInputCodec.rawWidth p = p.log2+1 := by
  have P : p < 2^(p.log2+1) := Nat.lt_log2_self
  have N : p.log2 ≠ 0 := by
    intro z
    simp [z] at P
    omega
  have L : (2 : Nat)^p.log2 ≤ p := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have S : (2 : Nat)^p.log2 < p := by
    apply lt_of_le_of_ne L
    intro e
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero N
    have h0 : p%2 = 0 := by
      rw [← e,hk,pow_succ]
      simp
    have h1 : p%2 = 1 :=
      Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
    omega
  have A : Nat.clog 2 p ≤ p.log2+1 := Nat.clog_le_of_le_pow P.le
  have B : p.log2 < Nat.clog 2 p := (Nat.lt_clog_iff_pow_lt (by decide)).mpr S
  unfold PrimeFieldFactorization.PublicFactorInputCodec.rawWidth
  omega

/-- The existing odd-prime arithmetic modulus, not a new mounted
word. At p=2 the existing width convention does not add this pad. -/
theorem prime_pad (p : Nat) [Fact p.Prime] (hp : 2 < p) :
    canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p = FrontHitTape.keyBits p++[false] := by
  have P : p < 2^(p.log2+1) := Nat.lt_log2_self
  rw [PublicNonmonicPowerIngress.mountedWidth,width_log2 p hp,canonical_range,FrontHitTape.keyBits,
    List.range_succ,List.map_append]
  simp [Nat.testBit_lt_two_pow P]

/-- Substitute the exact original modulus/guide receipt at the
reached large arm. Nothing in this entry assumes a cache lookup or
authoring the prime as a host natural at runtime. -/
theorem native_prime (p : Nat) [Fact p.Prime] (hp : 2 < p) (old : List FrontHitTape.Cell) :
    let m := PublicNonmonicPowerIngress.mountedWidth p
    let src : WordHead := ⟨[],canonicalBits m p⟩
    execute tick (wordCost m) ⟨.first,src,[.start],⟨[],[]⟩⟩ =
      (⟨.done,src,[.start],(SearchTape.ready (FrontHitTape.keyBits p) [] old).query⟩,[]) := by
  have N : FrontHitTape.keyBits p ≠ [] := by
    intro E
    have L := congrArg List.length E
    simp [FrontHitTape.keyBits] at L
  have L : (FrontHitTape.keyBits p).length+1 = PublicNonmonicPowerIngress.mountedWidth p := by
    simp [FrontHitTape.keyBits,PublicNonmonicPowerIngress.mountedWidth,width_log2 p hp]
  dsimp only
  simpa only [L,prime_pad p hp] using native_word (FrontHitTape.keyBits p) [] N old

end PrimeFieldTapeLedger.ReducedAddTape.PublicPrimeKeyPulse
