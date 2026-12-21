import FactorizationAlgebra.ConductorPrimaryProduct

namespace PrimeFieldFactorization.ConductorHilbertMoment
open Polynomial ExactMonic CyclotomicReferenceInput ConductorPrimaryFinish ConductorPrimaryProduct

abbrev HRow {p : Nat} (P : Packet p) (h : Nat) := Hilbert p P.degree (h+1)

/-- The literal original cyclotomic mark is embedded in the constant
Hilbert coordinate. No generator is selected in the larger algebra. -/
def embeddedMark {p : Nat} (P : Packet p) (h : Nat) : HRow P h :=
  constantVec (cycloOps P) (h+1) (fun i => P.mark[i.val])

def hilbertJ {p : Nat} (P : Packet p) (h : Nat) : HRow P h :=
  fun i => if i.val=1 then (cycloOps P).one else (cycloOps P).zero

theorem embeddedMark_read {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) :
    (hilbertModel P H t).read (embeddedMark P h) =
      AdjoinRoot.of (hilbertPoly P H t) (P.value P.mark) := by
  let _ : Fact (Irreducible P.modulus) := ⟨H.irreducible⟩
  have hh : Vector.ofFn (fun i : Fin P.degree => P.mark[i.val]) = P.mark := by
    ext i hi
    simp
  calc
    _ = AdjoinRoot.of (hilbertPoly P H t) ((cycloModel P H).read (fun i => P.mark[i.val])) :=
      tailModel_constant (cycloModel P H) (Nat.succ_pos h) (hilbertTail P t) _
    _ = _ := by rw [cycloModel_word P H,hh]

theorem hilbertJ_read {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (hh : 0 < h) :
    (hilbertModel P H t).read (hilbertJ P h) = AdjoinRoot.root (hilbertPoly P H t) := by
  let _ : Fact (Irreducible P.modulus) := ⟨H.irreducible⟩
  have he : (hilbertModel P H t).read (hilbertJ P h) =
      AdjoinRoot.mk (hilbertPoly P H t) (readVector (cycloModel P H) (hilbertJ P h)) :=
    tailModel_read (cycloModel P H) (Nat.succ_pos h) (hilbertTail P t) _
  rw [he,← AdjoinRoot.mk_X]
  congr 1
  ext i
  rw [coeff_readVector,coeff_X]
  by_cases hi : i < h+1
  · by_cases hz : i=1
    · simp [hz,hilbertJ,(cycloModel P H).one_spec,hh.ne']
    · simp [hi,hz,hilbertJ,(cycloModel P H).zero_spec]
  · have hn : i≠1 := by omega
    simp [hi,hn]

/-- The nonnegative exponent represents -jk modulo r. -/
def momentWeight (r k j : Nat) : Nat := r-((j*k)%r)

/-- A bounded direct Fourier candidate from the literal Hilbert
variable and its relative q-Frobenius orbit. Neither v nor a
Frobenius action word is an input. -/
def moment {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (inverse : Bool) (n : Nat) : HRow P h :=
  let o := hilbertOps P t
  let k := signDegree r P.degree inverse
  let z := embeddedMark P h
  let j := hilbertJ P h
  let q := p^P.degree
  ((List.range r).map fun i => o.mul (powerOps o z (momentWeight r k i))
    (powerOps o (powerOps o j (q^i)) n)).foldr o.add o.zero

theorem moment_read {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (hh : 0 < h) (inverse : Bool) (n : Nat) :
    (hilbertModel P H t).read (moment P t r inverse n) =
      ((List.range r).map fun i =>
        (AdjoinRoot.of (hilbertPoly P H t) (P.value P.mark))^
            (momentWeight r (signDegree r P.degree inverse) i) *
        ((AdjoinRoot.root (hilbertPoly P H t))^((p^P.degree)^i))^n).sum := by
  let m := hilbertModel P H t
  change m.read _ = _
  rw [moment,fold_add_read m,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  have hz : m.read (embeddedMark P h) =
      AdjoinRoot.of (hilbertPoly P H t) (P.value P.mark) := embeddedMark_read P H t
  have hj : m.read (hilbertJ P h) = AdjoinRoot.root (hilbertPoly P H t) := hilbertJ_read P H t hh
  simp [m.mul_spec,powerOps_read m,hz,hj]

/-- Check the actual relative Frobenius power of the computed candidate
in the same complete Hilbert residue representation. -/
def eigenFlag {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (inverse : Bool) (v : HRow P h) : Bool :=
  let o := hilbertOps P t
  o.eq (powerOps o v (p^P.degree))
    (o.mul (powerOps o (embeddedMark P h) (signDegree r P.degree inverse)) v)

theorem eigenFlag_iff {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (inverse : Bool) (v : HRow P h) :
    eigenFlag P t r inverse v=true ↔
      ((hilbertModel P H t).read v)^(p^P.degree) =
        (AdjoinRoot.of (hilbertPoly P H t) (P.value P.mark))^
          (signDegree r P.degree inverse) * (hilbertModel P H t).read v := by
  let m := hilbertModel P H t
  change (hilbertOps P t).eq _ _ = true ↔ _
  rw [m.eq_spec,m.mul_spec,powerOps_read m,powerOps_read m]
  exact by rw [show m.read (embeddedMark P h) =
    AdjoinRoot.of (hilbertPoly P H t) (P.value P.mark) from embeddedMark_read P H t]

/-- Compute the candidate's actual cube/general r-power with no ray
rows, then call the same exact scalar descent and marked finish. -/
def attempt {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (inverse : Bool) (n : Nat) : Option (Word P) :=
  let v := moment P t r inverse n
  if eigenFlag P t r inverse v then
    (assemble P t r v []).bind (finishQuotient r P inverse)
  else
    none

theorem attempt_exact {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (inverse : Bool) (n : Nat) (x : Word P) :
    attempt P t r inverse n=some x ↔
      eigenFlag P t r inverse (moment P t r inverse n)=true ∧
      ∃ rows, assemble P t r (moment P t r inverse n) []=some rows ∧
        finishQuotient r P inverse rows=some x := by
  cases h : eigenFlag P t r inverse (moment P t r inverse n) <;>
    simp [attempt,h,Option.bind_eq_some_iff]

theorem attempt_sound {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (inverse : Bool) (n : Nat) (x : Word P)
    (ha : attempt P t r inverse n=some x) :
    let v := (hilbertModel P H t).read (moment P t r inverse n)
    v^(p^P.degree) = (AdjoinRoot.of (hilbertPoly P H t) (P.value P.mark))^
      (signDegree r P.degree inverse)*v ∧
    (∃ (rows : HilbertRows P h), hilbertValue P (hilbertPoly P H t) rows=v^r ∧
      finishQuotient r P inverse rows=some x) ∧
    (P.value x)^(r^(P.height-1))=P.value P.mark ∧ orderOf (P.value x)=r^P.height := by
  obtain ⟨he,rows,hw,hf⟩ := (attempt_exact P t r inverse n x).mp ha
  obtain ⟨bs,hBs,hVal⟩ := assemble_sound P H t (moment P t r inverse n) [] rows hw
  cases hBs
  have hs : hilbertValue P (hilbertPoly P H t) rows =
      ((hilbertModel P H t).read (moment P t r inverse n))^r := by simpa using hVal
  have hh := hf
  unfold finishQuotient at hh
  obtain ⟨a,_,hh⟩ := Option.bind_eq_some_iff.mp hh
  exact ⟨(eigenFlag_iff P H t inverse _).mp he,⟨rows,hs,hf⟩,finish_sound P H inverse a x hh⟩

private def attemptTagged {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (inverse : Bool) (n : Nat) : Option (Nat × Word P) :=
  (attempt P t r inverse n).map fun out => (n,out)

/-- This branch is reachable only at the actual selected maximal-order
ideal class. Its finite attempts need no supplied Hilbert eigenword. -/
def maximalGenerator {p h : Nat} (a u r : Nat) (P : Packet p) (t : Fin (h+1) → ZMod p)
    (inverse : Bool) : Option (Nat × Word P) :=
  if P.branch = .higher ∧ 0 < h ∧ chooseRoute a p u r = some .maximalOrder then
    (List.range r).findSome? (attemptTagged P t r inverse)
  else
    none

theorem maximalGenerator_sound {p h : Nat} (a u r : Nat) (P : Packet p)
    (t : Fin (h+1) → ZMod p) (inverse : Bool) (n : Nat) (out : Word P)
    (hr : maximalGenerator a u r P t inverse=some (n,out)) :
    P.branch = .higher ∧ 0 < h ∧ chooseRoute a p u r = some .maximalOrder ∧
      n < r ∧ attempt P t r inverse n=some out := by
  unfold maximalGenerator at hr
  split at hr
  · rename_i h
    obtain ⟨i,hi,ht⟩ := List.exists_of_findSome?_eq_some hr
    unfold attemptTagged at ht
    obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp ht
    have hi' : i=n := congrArg Prod.fst he
    have hx' : x=out := congrArg Prod.snd he
    subst i
    subst x
    exact ⟨h.1,h.2.1,h.2.2,List.mem_range.mp hi,hx⟩
  · cases hr

theorem maximalGenerator_none_iff {p h : Nat} (a u r : Nat) (P : Packet p)
    (t : Fin (h+1) → ZMod p) (inverse : Bool)
    (h : P.branch = .higher ∧ 0 < h ∧ chooseRoute a p u r = some .maximalOrder) :
    maximalGenerator a u r P t inverse=none ↔ ∀ n < r, attempt P t r inverse n=none := by
  simp [maximalGenerator,h,attemptTagged,List.findSome?_eq_none_iff]

end PrimeFieldFactorization.ConductorHilbertMoment
