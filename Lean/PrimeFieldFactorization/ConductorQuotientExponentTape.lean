import PrimeFieldFactorization.ConductorRemainderTape
import PrimeFieldFactorization.ConductorScalarSymbolTape

namespace PrimeFieldTapeLedger.ReducedAddTape.ConductorQuotientExponentTape
open ConductorRemainderTape (classify)
open ConductorRemainderTape.Quotient (Work drive)
open ConductorScalarSymbolTape (Mount)
open ResultReissue (PowerState exponentFold)

structure Bank where
  frame : CycleFrame
  base : WordHead

def Bank.arm (b : Bank) (e : WordHead) : PowerState := .scan b.frame b.base e

def bank (u : Mount) (w q x : Nat) : Bank :=
  ⟨cycleFrameAt u.role w 1 0 q u.pa u.py u.po u.pm u.seen [],⟨u.bp,canonicalBits w x⟩⟩

inductive State where
  | divide (s : Work) (a b : Bank)
  | rewind (r : ConductorRemainderTape.State) (q e₁ e₂ : WordHead) (a b : Bank)
  | running (r : ConductorRemainderTape.State) (q : WordHead) (a : ConductorScalarSymbolTape.State)
  | malformed (r : ConductorRemainderTape.State) (q e₁ e₂ : WordHead) (a b : Bank)

private def driveDone (s : Work) : Bool :=
  match s.core.mode with | .done _ => true | _ => false

private def remount (s : Work) (a b : Bank) : State :=
  .rewind s.core ⟨s.qPast,[]⟩ ⟨s.expLeft,[]⟩ ⟨s.expRight,[]⟩ a b

/-- Each emitted quotient bit from the real division is simultaneously
written on two fresh exponent tapes. Rewind moves only one cell per
head, using the original input's left boundary to stop. The attached
exponent heads are consumed directly by the scalar controller. -/
def tick : State → State × List Bool
  | .divide s a b =>
    if driveDone s then (remount s a b,[])
    else let z := drive s; (.divide z.1 a b,z.2)
  | .rewind r q e₁ e₂ a b =>
    match q.past,e₁.past,e₂.past with
    | [],_,_ => (.running r q (.left (a.arm e₁) (b.arm e₂)),[])
    | v::vs,l::ls,h::hs => (.rewind r ⟨vs,v::q.rest⟩ ⟨ls,l::e₁.rest⟩ ⟨hs,h::e₂.rest⟩ a b,[])
    | _,_,_ => (.malformed r q e₁ e₂ a b,[])
  | .running r q a =>
    let z := ConductorScalarSymbolTape.tick a
    (.running r q z.1,z.2)
  | s@(.malformed _ _ _ _ _ _) => (s,[])

private theorem drive_idle (s : Work) (h : driveDone s=true) (n : Nat) :
    execute drive n s=(s,[]) := by
  have E : drive s=(s,[]) := by
    rcases s with ⟨⟨m,i,l,r⟩,q,x,y⟩
    cases m <;> first | rfl | cases h
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,E,ih,List.nil_append]

private theorem finish_drive (s z : Work) (a b : Bank) (out : List Bool) (n : Nat)
    (E : execute drive n s=(z,out)) (h : driveDone z=true) :
    ChargedSegment tick (.divide s a b) (remount z a b) out (n+1) := by
  induction n generalizing s out with
  | zero =>
    change (s,[])=(z,out) at E
    cases E
    exact ⟨1,Nat.le_refl _,by simp [execute,tick,h]⟩
  | succ n ih =>
    cases K : driveDone s with
    | true =>
      rw [drive_idle s K] at E
      cases E
      exact ⟨1,by omega,by simp [execute,tick,K]⟩
    | false =>
      rw [execute.eq_2] at E
      let F := execute drive n (drive s).1
      have P : F.1=z := congrArg Prod.fst E
      have Q : (drive s).2++F.2=out := congrArg Prod.snd E
      obtain ⟨k,hk,L⟩ := ih (drive s).1 F.2 (Prod.ext P rfl)
      refine ⟨k+1,by omega,?_⟩
      have J : tick (.divide s a b) = (.divide (drive s).1 a b,(drive s).2) := by simp [tick,K]
      simp only [execute.eq_2,J,L,Q]

private theorem rewind_run (r : ConductorRemainderTape.State) (a b : Bank)
    (qs ls hs qr lr hr lp hp : List Bool) (L : qs.length=ls.length) (H : qs.length=hs.length) :
    execute tick (qs.length+1) (.rewind r ⟨qs,qr⟩ ⟨ls++lp,lr⟩ ⟨hs++hp,hr⟩ a b) =
      (.running r ⟨[],qs.reverse++qr⟩ (.left (a.arm ⟨lp,ls.reverse++lr⟩) (b.arm ⟨hp,hs.reverse++hr⟩)),[]) := by
  induction qs generalizing ls hs qr lr hr with
  | nil =>
    cases ls <;> cases hs <;> first | rfl | simp_all
  | cons q qs ih =>
    cases ls with
    | nil => simp at L
    | cons l ls =>
      cases hs with
      | nil => simp at H
      | cons h hs =>
        have J : tick (.rewind r ⟨q::qs,qr⟩ ⟨(l::ls)++lp,lr⟩ ⟨(h::hs)++hp,hr⟩ a b) =
            (.rewind r ⟨qs,q::qr⟩ ⟨ls++lp,l::lr⟩ ⟨hs++hp,h::hr⟩ a b,[]) := rfl
        rw [List.length_cons,execute.eq_2,J]
        have I := ih ls hs (q::qr) (l::lr) (h::hr) (by simpa using L) (by simpa using H)
        simp only [I,List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append]

def mounted (u v : Mount) (n w q m x y : Nat) (tail : List Cell) : State :=
  .divide ⟨ConductorRemainderTape.start n w q m tail,[],u.ep,v.ep⟩ (bank u w q x) (bank v w q y)

def prepareCost (n w : Nat) := (ConductorRemainderTape.cost n w+1)+(w+1)

private theorem exponent_horner (bs : List Bool) (n : Nat) :
    exponentFold bs n = ConductorRemainderTape.horner bs n := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih => exact ih _

/-- The divider supplies both actual exponent heads to the prior scalar
clock, not a second encoded exponent. Even the original q input is
physically rewound to its original mount. The modulus/remainder scratch
stays at its exact old endpoint and retains any right suffix. -/
theorem mounted_quotient (u v : Mount) (n w q m x y : Nat) (tail : List Cell)
    (qfit : q<2^w) (mfit : m<2^n) (mp : 0<m) :
    ∃ (out : List Bool) (rows : List Digit), out.length=w ∧ exponentFold out 0=q/m ∧
      rows.length=n ∧ represented Digit.p rows=m ∧ represented Digit.x rows=q%m ∧
      ChargedSegment tick (mounted u v n w q m x y tail)
        (.running ⟨.done (classify (q%m)),[],[.start],rows.map .raw++ .stop::tail⟩
          ⟨[],(canonicalBits w q).reverse⟩ (ConductorScalarSymbolTape.mounted u v w q x y out))
        out (prepareCost n w) := by
  obtain ⟨out,rows,L,Q,W,V,R,E⟩ :=
    ConductorRemainderTape.Quotient.drive_run n w q m tail [] u.ep v.ep qfit mfit mp
  let c := classify (q%m)
  let r : ConductorRemainderTape.State := ⟨.done c,[],[.start],rows.map .raw++ .stop::tail⟩
  let a := bank u w q x
  let b := bank v w q y
  let z : Work := ⟨r,canonicalBits w q,out.reverse++u.ep,out.reverse++v.ep⟩
  have F : execute drive (ConductorRemainderTape.cost n w)
      ⟨ConductorRemainderTape.start n w q m tail,[],u.ep,v.ep⟩ = (z,out) := by
    simp only [List.append_nil] at E
    exact E
  have P := finish_drive _ z a b out _ F (by rfl)
  have LW : (canonicalBits w q).length=w := by simp [canonicalBits,encode_length]
  have LL : (canonicalBits w q).length=out.reverse.length := by simpa [LW] using L.symm
  have S := rewind_run r a b (canonicalBits w q) out.reverse out.reverse [] [] [] u.ep v.ep LL LL
  simp only [LW,List.reverse_reverse,List.append_nil] at S
  have T : ChargedSegment tick (remount z a b)
      (.running r ⟨[],(canonicalBits w q).reverse⟩ (ConductorScalarSymbolTape.mounted u v w q x y out))
      [] (w+1) := ⟨w+1,Nat.le_refl _,S⟩
  refine ⟨out,rows,L,by rw [exponent_horner,Q],W,V,R,?_⟩
  change ChargedSegment tick (.divide ⟨ConductorRemainderTape.start n w q m tail,[],u.ep,v.ep⟩ a b)
    (.running r ⟨[],(canonicalBits w q).reverse⟩ (ConductorScalarSymbolTape.mounted u v w q x y out))
    out ((ConductorRemainderTape.cost n w+1)+(w+1))
  simpa only [List.append_nil] using P.join T

/-- Use the unread cells of the actual q head and divisor rows, and
lend the existing exponent cursors' blank positions to the divider.
Both exponent prefixes are retained; this entry does not mount a new
arithmetic bank, encode q/r, or compute quotient bits in the host. -/
def withBanks (q : WordHead) (r : ConductorRemainderTape.State) (epL epR : List Bool)
    (a b : Bank) : State :=
  .divide ⟨{r with input := q.rest},q.past,epL,epR⟩ a b

/-- The actual quotient outputs become the two live power exponent
heads of arbitrary owned banks; the physical q cursor is restored. -/
theorem quotient_at (qHead : WordHead) (rBank : ConductorRemainderTape.State)
    (a b : Bank) (epL epR : List Bool) (n w q m : Nat) (tail : List Cell)
    (Q : qHead=⟨[],(canonicalBits w q).reverse⟩)
    (R : rBank=ConductorRemainderTape.ready .zero [] (encode n 0 0 m) tail)
    (qfit : q<2^w) (mfit : m<2^n) (mp : 0<m) :
    ∃ (out : List Bool) (rows : List Digit), out.length=w ∧ exponentFold out 0=q/m ∧
      rows.length=n ∧ represented Digit.p rows=m ∧ represented Digit.x rows=q%m ∧
      ChargedSegment tick (withBanks qHead rBank epL epR a b)
        (.running ⟨.done (classify (q%m)),[],[.start],rows.map .raw++ .stop::tail⟩ qHead
          (.left (a.arm ⟨epL,out⟩) (b.arm ⟨epR,out⟩))) out (prepareCost n w) := by
  obtain ⟨out,rows,L,D,W,V,U,E⟩ :=
    ConductorRemainderTape.Quotient.drive_run n w q m tail [] epL epR qfit mfit mp
  let rest : ConductorRemainderTape.State := ⟨.done (classify (q%m)),[],[.start],rows.map .raw++ .stop::tail⟩
  let z : Work := ⟨rest,canonicalBits w q,out.reverse++epL,out.reverse++epR⟩
  have P₀ : execute drive (ConductorRemainderTape.cost n w)
      ⟨ConductorRemainderTape.start n w q m tail,[],epL,epR⟩ = (z,out) := by
    simp only [List.append_nil] at E
    exact E
  have P := finish_drive _ z a b out _ P₀ (by rfl)
  have LW : (canonicalBits w q).length=w := by simp [canonicalBits,encode_length]
  have LL : (canonicalBits w q).length=out.reverse.length := by simpa [LW] using L.symm
  have S := rewind_run rest a b (canonicalBits w q) out.reverse out.reverse [] [] [] epL epR LL LL
  simp only [LW,List.reverse_reverse,List.append_nil] at S
  have T : ChargedSegment tick (remount z a b)
      (.running rest qHead (.left (a.arm ⟨epL,out⟩) (b.arm ⟨epR,out⟩))) [] (w+1) :=
    ⟨w+1,Nat.le_refl _,by rw [Q]; exact S⟩
  refine ⟨out,rows,L,by rw [exponent_horner,D],W,V,U,?_⟩
  have I : withBanks qHead rBank epL epR a b =
      .divide ⟨ConductorRemainderTape.start n w q m tail,[],epL,epR⟩ a b := by
    rw [Q,R] <;> rfl
  rw [I]
  have H := P.join T
  rw [List.append_nil] at H
  exact H

/-- The conductor congruence guarantees exactly the quotient the
symbol needs; there is no need to form a separate q−1 tape. -/
theorem conductor_exponent (q m : Nat) (mpos : 0<m) (H : q%m=1) :
    q/m=(q-1)/m := by
  have E := Nat.mod_add_div q m
  rw [H,Nat.mul_comm m (q/m)] at E
  have F : q-1=(q/m)*m := by omega
  rw [F,Nat.mul_div_cancel _ mpos]

theorem symbol_projection (s : ConductorScalarSymbolTape.State)
    (r : ConductorRemainderTape.State) (q : WordHead) (n : Nat) :
    execute tick n (.running r q s) =
      let z := execute ConductorScalarSymbolTape.tick n s
      (.running r q z.1,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [tick,ih]

/-- From genuine mounted q and r, this controller computes and mounts the
two actual exponent copies and immediately runs the scalar symbol. Only
the two evaluated base fields, initial arithmetic workspace, divisor,
and q's authentic input word are mounted premises. -/
theorem prepared_scalar_symbol_values (u v : Mount) (n w q m x y : Nat) (tail : List Cell)
    (qfit : q<2^w) (mfit : m<2^n) (mp : 0<m) (qbig : 1<q)
    (hx : x<q) (hy : y<q) (congruent : q%m=1) :
    let E := (q-1)/m
    let A := x^E%q
    let B := y^E%q
    ∃ (out : List Bool) (rows : List Digit) (sa sb : ConductorScalarSymbolTape.Snap),
      out.length=w ∧ exponentFold out 0=E ∧
      sa.word.rest = [] ∧ sb.word.rest = [] ∧
      sa.consumedValue w = A ∧ sb.consumedValue w = B ∧
      ChargedSegment tick (mounted u v n w q m x y tail)
        (.running ⟨.done .one,[],[.start],rows.map .raw++ .stop::tail⟩ ⟨[],(canonicalBits w q).reverse⟩
          (.done (decide (A≠0 ∧ B≠0 ∧ A≠B)) sa sb))
        out (prepareCost n w+ConductorScalarSymbolTape.cost w out) := by
  obtain ⟨out,rows,L,Q,_,_,_,P⟩ := mounted_quotient u v n w q m x y tail qfit mfit mp
  have exp : exponentFold out 0=(q-1)/m := Q.trans (conductor_exponent q m mp congruent)
  obtain ⟨sa,sb,ea,eb,VA,VB,t,ht,F⟩ := ConductorScalarSymbolTape.mounted_symbol_values u v w q x y out qfit qbig hx hy
  rw [congruent] at P
  change ChargedSegment tick _ (.running ⟨.done .one,[],[.start],rows.map .raw++ .stop::tail⟩
    ⟨[],(canonicalBits w q).reverse⟩ (ConductorScalarSymbolTape.mounted u v w q x y out)) _ _ at P
  rw [exp] at F VA VB
  have LIFT := symbol_projection (ConductorScalarSymbolTape.mounted u v w q x y out)
    ⟨.done .one,[],[.start],rows.map .raw++ .stop::tail⟩ ⟨[],(canonicalBits w q).reverse⟩ t
  rw [F] at LIFT
  exact ⟨out,rows,sa,sb,L,exp,ea,eb,VA,VB,by simpa only [List.append_nil] using P.join ⟨t,ht,LIFT⟩⟩

theorem prepared_scalar_symbol (u v : Mount) (n w q m x y : Nat) (tail : List Cell)
    (qfit : q<2^w) (mfit : m<2^n) (mp : 0<m) (qbig : 1<q)
    (hx : x<q) (hy : y<q) (congruent : q%m=1) :
    let E := (q-1)/m
    let A := x^E%q
    let B := y^E%q
    ∃ (out : List Bool) (rows : List Digit) (sa sb : ConductorScalarSymbolTape.Snap),
      out.length=w ∧ exponentFold out 0=E ∧
      ChargedSegment tick (mounted u v n w q m x y tail)
        (.running ⟨.done .one,[],[.start],rows.map .raw++ .stop::tail⟩ ⟨[],(canonicalBits w q).reverse⟩
          (.done (decide (A≠0 ∧ B≠0 ∧ A≠B)) sa sb))
        out (prepareCost n w+ConductorScalarSymbolTape.cost w out) := by
  obtain ⟨out,rows,sa,sb,L,E,_,_,_,_,H⟩ :=
    prepared_scalar_symbol_values u v n w q m x y tail qfit mfit mp qbig hx hy congruent
  exact ⟨out,rows,sa,sb,L,E,H⟩

end PrimeFieldTapeLedger.ReducedAddTape.ConductorQuotientExponentTape
