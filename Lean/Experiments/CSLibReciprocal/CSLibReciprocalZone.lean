import CSLibReciprocalBoot

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

inductive ZoneBootPhase
  | seek | measure | toEnd | inner (first : Bool) | outer | backA | backB | allocated
  deriving DecidableEq

private def zoneBootEncode : ZoneBootPhase → Option Bool ⊕ Fin 6
  | .inner b => .inl (some b)
  | .allocated => .inl none
  | .seek => .inr 0
  | .measure => .inr 1
  | .toEnd => .inr 2
  | .outer => .inr 3
  | .backA => .inr 4
  | .backB => .inr 5

private def zoneBootDecode : Option Bool ⊕ Fin 6 → ZoneBootPhase
  | .inl (some b) => .inner b
  | .inl none => .allocated
  | .inr r => match r.val with
    | 0 => .seek | 1 => .measure | 2 => .toEnd | 3 => .outer | 4 => .backA | _ => .backB

instance : Finite ZoneBootPhase :=
  Finite.of_injective zoneBootEncode
    (show Function.LeftInverse zoneBootDecode zoneBootEncode from fun q => by cases q <;> rfl).injective

def zoneGlyph {n : Nat} (first inside : Bool) : Option (DrainSymbol n) :=
  some (.inr (.inl (newZoneCell first inside)))

def zoneRulerMark {n : Nat} : Option (DrainSymbol n) :=
  some (.inr (.inr { BCell.empty with mark := true }))

structure ZoneBootAction (n : Nat) where
  a : Option (Option (DrainSymbol n))
  ma : SignType
  b : Option (Option (DrainSymbol n))
  mb : SignType
  next : Option ZoneBootPhase

/-- One measured A band produces the unary ruler; the two adjacent
physical B traversals allocate the new zone and remove the ruler.
Rows need no level, width, original input, or absolute position. -/
def zoneBootPlan {n : Nat} : ZoneBootPhase → Option (ACell n Unit) → BCell Unit → ZoneBootAction n
  | .seek,a,_ =>
    if a.isSome then ⟨none,1,none,0,some .seek⟩ else ⟨none,-1,none,0,some .measure⟩
  | .measure,a,_ =>
    if a.any (fun c => c.center || c.start) then ⟨none,0,some zoneRulerMark,1,some .toEnd⟩
    else ⟨none,-1,some zoneRulerMark,1,some .measure⟩
  | .toEnd,a,_ =>
    if a.isSome then ⟨none,1,none,0,some .toEnd⟩ else ⟨none,0,none,-1,some (.inner true)⟩
  | .inner first,_,b =>
    if b.mark then ⟨some (zoneGlyph first true),1,none,-1,some (.inner false)⟩
    else ⟨none,0,none,1,some .outer⟩
  | .outer,_,b =>
    if b.mark then ⟨some (zoneGlyph false false),1,some none,1,some .outer⟩
    else ⟨none,-1,none,0,some .backA⟩
  | .backA,a,_ =>
    if a.any (·.start) then ⟨none,0,none,0,some .backB⟩
    else ⟨none,-1,none,0,some .backA⟩
  | .backB,_,b =>
    if b.home then ⟨none,0,none,1,some .allocated⟩ else ⟨none,0,none,-1,some .backB⟩
  | .allocated,_,_ => ⟨none,0,none,0,none⟩

def zoneBootMachine (n : Nat) : MultiTapeTM 2 (DrainSymbol n) ZoneBootPhase :=
  MultiTapeTM.ofTr .seek fun q _ w =>
    let p := zoneBootPlan q (readA (w 0)) (readB (w 1))
    ⟨0,![(p.a,p.ma),(p.b,p.mb)],none,p.next⟩

def zoneBoard {n : Nat} (q : Option ZoneBootPhase) (A B : ℤ → Option (DrainSymbol n)) (x y : ℤ) :
    Cfg 2 (DrainSymbol n) ZoneBootPhase [] :=
  ⟨q,0,![A,B],![x,y],[]⟩

def zoneStart {n m : Nat} (s : Cfg 2 (DrainSymbol n) (BootControl m) []) :
    Cfg 2 (DrainSymbol n) ZoneBootPhase [] :=
  ⟨some .seek,0,s.workTapes,s.workTapePos,[]⟩

private def zoneWrite {n : Nat} (A : ℤ → Option (DrainSymbol n)) (p : ℤ) :
    Option (Option (DrainSymbol n)) → ℤ → Option (DrainSymbol n)
  | none => A
  | some a => Function.update A p a

private theorem zoneStep {n : Nat} (q : ZoneBootPhase) (A B : ℤ → Option (DrainSymbol n)) (x y : ℤ) :
    let a := zoneBootPlan q (readA (A x)) (readB (B y))
    (zoneBootMachine n).step (zoneBoard (some q) A B x y) =
      zoneBoard a.next (zoneWrite A x a.a) (zoneWrite B y a.b) (x+a.ma) (y+a.mb) := by
  intro a
  rw [MultiTapeTM.step_of_state rfl]
  simp only [zoneBootMachine,MultiTapeTM.tr_ofTr]
  apply Cfg.ext
  · rfl
  · simp [Action.apply,moveInputPos_zero,zoneBoard]
  · funext j z
    fin_cases j
    · simp [Action.apply,Cfg.workTapeSymbols,zoneBoard,zoneWrite,a]
      cases E : (zoneBootPlan q (readA (A x)) (readB (B y))).a
      · simp
      · by_cases Eq : z=x <;> simp [Function.update,Eq]
    · simp [Action.apply,Cfg.workTapeSymbols,zoneBoard,zoneWrite,a]
      cases E : (zoneBootPlan q (readA (A x)) (readB (B y))).b
      · simp
      · by_cases Eq : z=y <;> simp [Function.update,Eq]
  · funext j
    fin_cases j <;> rfl
  · rfl

private theorem runRows {n : Nat} (C : Nat → Cfg 2 (DrainSymbol n) ZoneBootPhase []) (t : Nat)
    (H : ∀ j<t, (zoneBootMachine n).step (C j) = C (j+1)) :
    (zoneBootMachine n).runFrom (C 0) t = C t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [MultiTapeTM.runFrom_succ,ih (fun j h => H j (h.trans (Nat.lt_succ_self _))),H t (Nat.lt_succ_self _)]

def zoneRuler {n : Nat} (B : ℤ → Option (DrainSymbol n)) (lo hi : ℤ) (z : ℤ) :=
  if lo≤z ∧ z<hi then zoneRulerMark (n:=n) else B z

/-- Proof description of the prefix of the new zone already present
on the real A tape, not a bulk machine write. -/
def zonePaint {n : Nat} (A : ℤ → Option (DrainSymbol n)) (p w e : ℤ) (z : ℤ) :=
  if p≤z ∧ z<e then zoneGlyph (decide (z=p)) (decide (z<p+w)) else A z

private theorem ruler_empty {n : Nat} (B : ℤ → Option (DrainSymbol n)) (p : ℤ) :
    zoneRuler B p p = B := by funext z; simp [zoneRuler,show ¬(p≤z ∧ z<p) by omega]

private theorem paint_empty {n : Nat} (A : ℤ → Option (DrainSymbol n)) (p w : ℤ) :
    zonePaint A p w p = A := by funext z; simp [zonePaint,show ¬(p≤z ∧ z<p) by omega]

private theorem ruler_push {n : Nat} (B : ℤ → Option (DrainSymbol n)) (lo hi : ℤ) (H : lo≤hi) :
    Function.update (zoneRuler B lo hi) hi zoneRulerMark = zoneRuler B lo (hi+1) := by
  funext z
  by_cases Z : z=hi
  · subst z; simp [zoneRuler,H]
  · rw [Function.update_of_ne Z]
    have K : (lo≤z ∧ z<hi)=(lo≤z ∧ z<hi+1) := propext (by omega)
    simp only [zoneRuler,K]

private theorem ruler_pop {n : Nat} (B : ℤ → Option (DrainSymbol n)) (lo hi : ℤ) (V : B lo = none) :
    Function.update (zoneRuler B lo hi) lo none = zoneRuler B (lo+1) hi := by
  funext z
  by_cases Z : z=lo
  · subst z; simp [zoneRuler,V]
  · rw [Function.update_of_ne Z]
    have K : (lo≤z ∧ z<hi)=(lo+1≤z ∧ z<hi) := propext (by omega)
    simp only [zoneRuler,K]

private theorem paint_push {n : Nat} (A : ℤ → Option (DrainSymbol n)) (p w e : ℤ) (H : p≤e) :
    Function.update (zonePaint A p w e) e (zoneGlyph (decide (e=p)) (decide (e<p+w))) =
      zonePaint A p w (e+1) := by
  funext z
  by_cases Z : z=e
  · subst z; simp [zonePaint,H]
  · rw [Function.update_of_ne Z]
    have K : (p≤z ∧ z<e)=(p≤z ∧ z<e+1) := propext (by omega)
    simp only [zonePaint,K]

/-- Every passed position is inside the previous encoded band; the
fixed flagged beginning, rather than a host counter, ends measurement. -/
structure ZoneFootprint {n : Nat} (A B : ℤ → Option (DrainSymbol n)) (p w : Nat) : Prop where
  width : 0<w
  fits : w≤p
  occupied : ∀ j<p, (readA (A (j:ℤ))).isSome = true
  stop : readA (A (p:ℤ)) = none
  measure : ∀ j, p-w≤j → j<p →
    (readA (A (j:ℤ))).any (fun c => c.center || c.start) = decide (j=p-w)
  home : B 0 = bootHome
  positive : ∀ z>0, B z=none

private theorem seekRun {n : Nat} {A B : ℤ → Option (DrainSymbol n)} {p w : Nat}
    (F : ZoneFootprint A B p w) :
    (zoneBootMachine n).runFrom (zoneBoard (some .seek) A B 0 1) (p+1) =
      zoneBoard (some .measure) A B ((p:ℤ)-1) 1 := by
  have E := runRows (fun j => zoneBoard (some .seek) A B (j:ℤ) 1) p
    (fun j h => by
      simp [zoneStep,zoneBootPlan,F.occupied j h,zoneWrite])
  simp only [Nat.cast_zero] at E
  rw [MultiTapeTM.runFrom_add,E,MultiTapeTM.runFrom_one,zoneStep]
  simp [zoneBootPlan,F.stop,zoneWrite,sub_eq_add_neg]

private theorem measureRun {n : Nat} {A B : ℤ → Option (DrainSymbol n)} {p w : Nat}
    (F : ZoneFootprint A B p w) :
    (zoneBootMachine n).runFrom (zoneBoard (some .measure) A B ((p:ℤ)-1) 1) w =
      zoneBoard (some .toEnd) A (zoneRuler B 1 ((w:ℤ)+1)) (p-w:Nat) ((w:ℤ)+1) := by
  have hW := F.width
  have hP := F.fits
  let C (j : Nat) := zoneBoard (some .measure) A (zoneRuler B 1 (j+1 : ℤ))
    ((p:ℤ)-1-j) (j+1 : ℤ)
  have E := runRows C (w-1) (fun j h => by
    have X : (p:ℤ)-1-j = ((p-1-j:Nat):ℤ) := by omega
    have H := F.measure (p-1-j) (by omega) (by omega)
    rw [←X] at H
    have N : p-1-j≠p-w := by omega
    simp only [N,decide_false] at H
    simp only [C,zoneStep,zoneBootPlan,H,Bool.false_eq_true,ite_false,zoneWrite,
      ruler_push B 1 (j+1) (by omega),SignType.coe_neg_one,SignType.coe_one,Int.natCast_succ]
    congr 1
    omega)
  have X : (p:ℤ)-1-((w-1:Nat):ℤ)=((p-w:Nat):ℤ) := by omega
  have Y : ((w-1:Nat):ℤ)+1=(w:ℤ) := by omega
  have H := F.measure (p-w) (Nat.le_refl _) (by omega)
  simp only [decide_true] at H
  simp only [C,Nat.cast_zero,zero_add,sub_zero,ruler_empty,X,Y] at E
  conv_lhs => rw [show w=(w-1)+1 by omega]
  rw [MultiTapeTM.runFrom_add,E,MultiTapeTM.runFrom_one,zoneStep]
  simp [zoneBootPlan,H,zoneWrite,ruler_push B 1 w (by omega)]

private theorem toEndRun {n : Nat} {A B : ℤ → Option (DrainSymbol n)} {p w : Nat}
    (F : ZoneFootprint A B p w) :
    (zoneBootMachine n).runFrom
        (zoneBoard (some .toEnd) A (zoneRuler B 1 ((w:ℤ)+1)) (p-w:Nat) ((w:ℤ)+1)) (w+1) =
      zoneBoard (some (.inner true)) A (zoneRuler B 1 ((w:ℤ)+1)) p w := by
  let C (j : Nat) := zoneBoard (some .toEnd) A (zoneRuler B 1 ((w:ℤ)+1))
    (((p-w:Nat):ℤ)+j) ((w:ℤ)+1)
  have hP := F.fits
  have E := runRows C w (fun j h => by
    have X : ((p-w:Nat):ℤ)+j=((p-w+j:Nat):ℤ) := by omega
    have H := F.occupied (p-w+j) (by omega)
    rw [←X] at H
    simp [C,zoneStep,zoneBootPlan,H,zoneWrite,add_assoc])
  have X : ((p-w:Nat):ℤ)+w=(p:ℤ) := by omega
  simp only [C,Nat.cast_zero,add_zero,X] at E
  rw [MultiTapeTM.runFrom_add,E,MultiTapeTM.runFrom_one,zoneStep]
  simp [zoneBootPlan,F.stop,zoneWrite]

private theorem innerRun {n : Nat} {A B : ℤ → Option (DrainSymbol n)} {p w : Nat}
    (F : ZoneFootprint A B p w) :
    (zoneBootMachine n).runFrom (zoneBoard (some (.inner true)) A (zoneRuler B 1 (w+1 : ℤ)) p w) (w+1) =
      zoneBoard (some .outer) (zonePaint A p w (p+w : ℤ)) (zoneRuler B 1 (w+1 : ℤ)) (p+w : ℤ) 1 := by
  let C (j : Nat) := zoneBoard (some (.inner (decide (j=0)))) (zonePaint A p w (p+j : ℤ))
    (zoneRuler B 1 (w+1 : ℤ)) (p+j : ℤ) ((w:ℤ)-j)
  have hW := F.width
  have E := runRows C w (fun j h => by
    have K : 1≤(w:ℤ)-j ∧ (w:ℤ)-j<(w:ℤ)+1 := by omega
    have V : (readB (zoneRuler B 1 (w+1 : ℤ) ((w:ℤ)-j))).mark=true := by
      simp only [zoneRuler,ite_eq_left K]; rfl
    have Q : ((p:ℤ)+j=p)=(j=0) := propext (by omega)
    have S : (p:ℤ)+j<(p:ℤ)+w := by omega
    have G : zoneGlyph (n:=n) (decide (j=0)) true = zoneGlyph (decide ((p:ℤ)+j=p))
          (decide ((p:ℤ)+j<(p:ℤ)+w)) := by simp [Q,S]
    simp only [C,zoneStep,zoneBootPlan,V,ite_true,zoneWrite,G,
      paint_push A p w (p+j) (by omega),SignType.coe_neg_one,SignType.coe_one,Int.natCast_succ,
      Nat.succ_ne_zero,decide_false]
    rw [show (p:ℤ)+j+1=(p:ℤ)+(j+1:ℤ) by omega,
      show (w:ℤ)-j+(-1:ℤ)=(w:ℤ)-(j+1:ℤ) by omega])
  simp only [C,decide_true,Nat.cast_zero,add_zero,sub_zero,paint_empty,sub_self] at E
  have H : (readB (zoneRuler B 1 (w+1 : ℤ) 0)).mark=false := by
    simp only [zoneRuler,ite_eq_right (by omega : ¬(1≤(0:ℤ) ∧ (0:ℤ)<w+1)),F.home]; rfl
  rw [MultiTapeTM.runFrom_add,E,MultiTapeTM.runFrom_one,zoneStep]
  simp [zoneBootPlan,H,zoneWrite]

private theorem outerRun {n : Nat} {A B : ℤ → Option (DrainSymbol n)} {p w : Nat}
    (F : ZoneFootprint A B p w) :
    (zoneBootMachine n).runFrom
      (zoneBoard (some .outer) (zonePaint A p w (p+w : ℤ)) (zoneRuler B 1 (w+1 : ℤ)) (p+w : ℤ) 1) (w+1) =
      zoneBoard (some .backA) (zonePaint A p w (p+2*w : ℤ)) B (p+2*w-1 : ℤ) (w+1 : ℤ) := by
  let C (j : Nat) := zoneBoard (some .outer) (zonePaint A p w (p+w+j : ℤ))
    (zoneRuler B (j+1 : ℤ) (w+1 : ℤ)) (p+w+j : ℤ) (j+1 : ℤ)
  have hW := F.width
  have E := runRows C w (fun j h => by
    have K : (j:ℤ)+1≤(j:ℤ)+1 ∧ (j:ℤ)+1<(w:ℤ)+1 := by omega
    have V : (readB (zoneRuler B (j+1 : ℤ) (w+1 : ℤ) (j+1 : ℤ))).mark=true := by
      simp only [zoneRuler,ite_eq_left K]; rfl
    have Q : ¬((p:ℤ)+w+j=p) := by omega
    have S : ¬((p:ℤ)+w+j<(p:ℤ)+w) := by omega
    have G : zoneGlyph (n:=n) false false = zoneGlyph (decide ((p:ℤ)+w+j=p))
        (decide ((p:ℤ)+w+j<(p:ℤ)+w)) := by simp [Q,S]
    simp only [C,zoneStep,zoneBootPlan,V,ite_true,zoneWrite,G,
      paint_push A p w (p+w+j) (by omega),ruler_pop B (j+1) (w+1) (F.positive _ (by omega)),
      SignType.coe_one,Int.natCast_succ,←add_assoc])
  have X : (p:ℤ)+w+w=(p:ℤ)+2*w := by omega
  simp only [C,Nat.cast_zero,add_zero,zero_add,ruler_empty,X] at E
  have V : (readB (B (w+1 : ℤ))).mark=false := by rw [F.positive _ (by omega)]; rfl
  rw [MultiTapeTM.runFrom_add,E,MultiTapeTM.runFrom_one,zoneStep]
  simp [zoneBootPlan,V,zoneWrite,sub_eq_add_neg]

/-- Allocation from the actual old filled footprint. The cursor is
on the final new outer cell, the positive scratch is cleared, and
the real back-to-inner phase has been entered. No token is read. -/
theorem mountedZoneAllocate {n : Nat} {A B : ℤ → Option (DrainSymbol n)} {p w : Nat}
    (F : ZoneFootprint A B p w) :
    (zoneBootMachine n).runFrom (zoneBoard (some .seek) A B 0 1) (p+4*w+4) =
      zoneBoard (some .backA) (zonePaint A p w (p+2*w : ℤ)) B (p+2*w-1 : ℤ) (w+1 : ℤ) := by
  rw [show p+4*w+4=(p+1)+(w+((w+1)+((w+1)+(w+1)))) by omega,
    MultiTapeTM.runFrom_add,seekRun F,MultiTapeTM.runFrom_add,measureRun F,
    MultiTapeTM.runFrom_add,toEndRun F,MultiTapeTM.runFrom_add,innerRun F,outerRun F]

private theorem backARun {n : Nat} {A B : ℤ → Option (DrainSymbol n)} {p w : Nat}
    (F : ZoneFootprint A B p w) :
    (zoneBootMachine n).runFrom
        (zoneBoard (some .backA) (zonePaint A p w (p+2*w : ℤ)) B (p+2*w-1 : ℤ) (w+1 : ℤ)) (2*w) =
      zoneBoard (some .backB) (zonePaint A p w (p+2*w : ℤ)) B p (w+1 : ℤ) := by
  let C (j : Nat) := zoneBoard (some .backA) (zonePaint A p w (p+2*w : ℤ)) B
    ((p:ℤ)+2*w-1-j) ((w:ℤ)+1)
  have hW := F.width
  have E := runRows C (2*w-1) (fun j h => by
    let x := (p:ℤ)+2*w-1-j
    have H : (p:ℤ)≤x ∧ x<(p:ℤ)+2*w := by dsimp [x]; omega
    have K : x≠p := by dsimp [x]; omega
    have V : (readA (zonePaint A p w (p+2*w : ℤ) x)).any (·.start)=false := by
      simp only [zonePaint,ite_eq_left H,K,decide_false]; rfl
    dsimp only [x] at V
    simp only [C,zoneStep,zoneBootPlan,V,Bool.false_eq_true,ite_false,zoneWrite,SignType.coe_neg_one,
      SignType.coe_zero,add_zero,Int.natCast_succ]
    congr 1
    omega)
  have X : (p:ℤ)+2*w-1-((2*w-1:Nat):ℤ)=p := by omega
  simp only [C,Nat.cast_zero,sub_zero,X] at E
  have H : (p:ℤ)≤p ∧ (p:ℤ)<(p:ℤ)+2*w := by omega
  have V : (readA (zonePaint A p w (p+2*w : ℤ) p)).any (·.start)=true := by
    simp only [zonePaint,ite_eq_left H,decide_true]; rfl
  conv_lhs => rw [show 2*w=(2*w-1)+1 by omega]
  rw [MultiTapeTM.runFrom_add,E,MultiTapeTM.runFrom_one,zoneStep]
  simp [zoneBootPlan,V,zoneWrite]

private theorem backBRun {n : Nat} {A B : ℤ → Option (DrainSymbol n)} {p w : Nat}
    (F : ZoneFootprint A B p w) :
    (zoneBootMachine n).runFrom
      (zoneBoard (some .backB) (zonePaint A p w (p+2*w : ℤ)) B p (w+1 : ℤ)) (w+2) =
        zoneBoard (some .allocated) (zonePaint A p w (p+2*w : ℤ)) B p 1 := by
  let C (j : Nat) := zoneBoard (some .backB) (zonePaint A p w (p+2*w : ℤ)) B p ((w:ℤ)+1-j)
  have E := runRows C (w+1) (fun j h => by
    have V : (readB (B ((w:ℤ)+1-j))).home=false := by
      rw [F.positive _ (by omega)]; rfl
    simp only [C,zoneStep,zoneBootPlan,V,Bool.false_eq_true,ite_false,zoneWrite,SignType.coe_neg_one,
      SignType.coe_zero,add_zero,Int.natCast_succ]
    congr 1
    omega)
  simp only [C,Nat.cast_zero,sub_zero,Int.natCast_succ,sub_self] at E
  rw [show w+2=(w+1)+1 by omega,MultiTapeTM.runFrom_add,E,MultiTapeTM.runFrom_one,zoneStep]
  simp [zoneBootPlan,F.home,zoneWrite,bootHome,readB,homeCell]

/-- End of one complete physical allocation. Both cursors are directly
usable for the next fill: A at the first new inner cell, B at its
positive home-adjacent position. B has its full original contents. -/
theorem mountedZoneAllocated {n : Nat} {A B : ℤ → Option (DrainSymbol n)} {p w : Nat}
    (F : ZoneFootprint A B p w) :
    (zoneBootMachine n).runFrom (zoneBoard (some .seek) A B 0 1) (p+7*w+6) =
      zoneBoard (some .allocated) (zonePaint A p w (p+2*w : ℤ)) B p 1 := by
  rw [show p+7*w+6=(p+4*w+4)+(2*w+(w+2)) by omega,MultiTapeTM.runFrom_add,mountedZoneAllocate F,
    MultiTapeTM.runFrom_add,backARun F,backBRun F]

private theorem positive_width_le (J : Nat) : 2^J≤zs J := by
  have := Nat.one_le_two_pow (n:=J)
  simp only [zs,pow_succ]
  omega

theorem encodedZoneFootprint {n : Nat} (Z : Fin n → ZTrack Unit) (J : Nat)
    (B : ℤ → Option (DrainSymbol n)) (H : B 0=bootHome) (P : ∀ z>0, B z=none) :
    ZoneFootprint (encA Z J none) B (zs J) (2^J) := by
  refine ⟨by positivity,positive_width_le J,?_,?_,?_,H,P⟩
  · intro j h
    rw [readA_encA_nat]
    by_cases U : j=0
    · subst j; rfl
    · have R := lvl_lt_of_lt_zs (by omega : 1≤j) h
      simp [aCell,U,R]
  · rw [readA_encA_nat]
    have N : zs J≠0 := by have := one_le_zs J; omega
    simp [aCell,N,lvl_zs]
  · intro j h K
    rw [readA_encA_nat]
    cases J with
    | zero =>
      have E : j=0 := by simpa [zs] using K
      subst j
      rfl
    | succ J =>
      have W : zs (J+1)-2^(J+1)=zs J := by rw [zs_succ]; omega
      rw [W] at h ⊢
      have L := lvl_eq h K
      have N := one_le_zs J
      have O := off_eq h K
      have D : (j-zs J=0)=(j=zs J) := propext (by omega)
      simp [aCell,show j≠0 by omega,L,zoneCell,O,D]

private theorem zoneCell_matches {n : Nat} (Z : Fin n → ZTrack Unit) (J : Nat)
    (W : ∀ i s, (Z i).zone s J=List.replicate (2^J) none) {j : Nat}
    (H₁ : zs J≤j) (H₂ : j<zs (J+1)) :
    zoneCell Z none j = (newZoneCell (decide (j=zs J)) (decide (j<zs J+2^J)) : ACell n Unit) := by
  have L := lvl_eq H₁ H₂
  have O := off_eq H₁ H₂
  have E : (j-zs J=0)=(j=zs J) := propext (by omega)
  have F : (j-zs J<2^J)=(j<zs J+2^J) := propext (by omega)
  simp [zoneCell,newZoneCell,L,O,E,F,W,List.getElem?_replicate]

theorem zonePaint_encoded {n : Nat} (Z : Fin n → ZTrack Unit) (J : Nat)
    (W : ∀ i s, (Z i).zone s J=List.replicate (2^J) none) :
    zonePaint (encA Z J none) (zs J) (2^J : Nat) ((zs J:ℤ)+2*(2^J:Nat)) =
      encA Z (J+1) none := by
  funext z
  cases z with
  | negSucc j =>
    have H : ¬((zs J:ℤ)≤Int.negSucc j ∧ Int.negSucc j<(zs J:ℤ)+2*(2^J:Nat)) := by omega
    simp only [zonePaint,ite_eq_right H,encA,ite_eq_right (by omega : ¬(0:ℤ)≤Int.negSucc j)]
  | ofNat j =>
    change zonePaint (encA Z J none) _ _ _ (j:ℤ)=encA Z (J+1) none (j:ℤ)
    have S : ((zs J:ℤ)+2*(2^J:Nat))=(zs (J+1):ℤ) := by
      rw [zs_succ,pow_succ]; push_cast; omega
    rw [S]
    by_cases H₀ : j<zs J
    · have P : ¬((zs J:ℤ)≤(j:ℤ) ∧ (j:ℤ)<(zs (J+1):ℤ)) := by omega
      simp only [zonePaint,ite_eq_right P,encA_natCast]
      by_cases Z₀ : j=0
      · subst j; rfl
      · have R := lvl_lt_of_lt_zs (by omega : 1≤j) H₀
        simp [aCell,Z₀,R,R.trans (Nat.lt_succ_self _)]
    · by_cases H₁ : j<zs (J+1)
      · have P : (zs J:ℤ)≤(j:ℤ) ∧ (j:ℤ)<(zs (J+1):ℤ) := by omega
        have L := lvl_eq (by omega : zs J≤j) H₁
        have Z₀ : j≠0 := by have := one_le_zs J; omega
        simp only [zonePaint,ite_eq_left P,encA_natCast,aCell,ite_eq_right Z₀,L,
          ite_eq_left (Nat.lt_succ_self _),Option.map_some,zoneCell_matches Z J W (by omega) H₁]
        simp only [zoneGlyph,Option.some.injEq,Sum.inr.injEq,Sum.inl.injEq,Int.ofNat_inj]
        have D : ((j:ℤ)<(zs J:ℤ)+((2^J:Nat):ℤ))=(j<zs J+2^J) := propext (by norm_cast)
        simp only [D]
      · have P : ¬((zs J:ℤ)≤(j:ℤ) ∧ (j:ℤ)<(zs (J+1):ℤ)) := by omega
        have N := one_le_zs (J+1)
        have R : ¬lvl j<J+1 := fun h => H₁ (lt_zs_of_lvl_lt (by omega) h)
        have R' : ¬lvl j<J := fun h => R (h.trans (Nat.lt_succ_self _))
        simp only [zonePaint,ite_eq_right P,encA_natCast,aCell,ite_eq_right (show j≠0 by omega),
          ite_eq_right R,ite_eq_right R']

/-- Exact official next blank zone, allocated by the above two-head
machine at a physical cost, without changing any cell of the old
mirror tape. EOF and remaining tokens are still exactly where they
were, since this allocation only used addresses above B home. -/
theorem mountedEncodedZone {n : Nat} (Z : Fin n → ZTrack Unit) (J : Nat)
    (W : ∀ i s, (Z i).zone s J=List.replicate (2^J) none)
    (B : ℤ → Option (DrainSymbol n)) (H : B 0=bootHome) (P : ∀ z>0, B z=none) :
    (zoneBootMachine n).runFrom (zoneBoard (some .seek) (encA Z J none) B 0 1) (zs J+7*2^J+6) =
      zoneBoard (some .allocated) (encA Z (J+1) none) B (zs J:ℤ) 1 := by
  rw [mountedZoneAllocated (encodedZoneFootprint Z J B H P),zonePaint_encoded Z J W]

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
