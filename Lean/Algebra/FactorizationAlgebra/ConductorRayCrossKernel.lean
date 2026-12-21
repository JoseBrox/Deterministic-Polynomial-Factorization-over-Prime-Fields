import FactorizationAlgebra.ConductorRayCrossRow
import FactorizationAlgebra.AffineModularSpan

namespace PrimeFieldFactorization.ConductorRayCrossKernel

open CyclotomicReferenceInput ConductorRayComplement ConductorPrimaryProduct
open NativeKernel ConductorRayCrossRow ExactMonic

/-- Inputs of one original horizontal class action. Neither the matrix
    nor its solved Hilbert word belongs to the source case. -/
structure Case (p d n : Nat) where
  exponent : Nat
  image : Hilbert p d n
  rays : List (LiftRay p d n)

abbrev Entry (p d n : Nat) := Case p d n × Row p d n

def gather {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r : Nat) :
    List (Case p P.degree (h+1)) → Option (List (Entry p P.degree (h+1)))
  | [] => some []
  | c::cs => do
    let row ← ConductorRayCrossRow.run P t r c.exponent c.image c.rays
    let last ← gather P t r cs
    pure ((c,row)::last)

theorem gather_sound {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r : Nat)
    (cs : List (Case p P.degree (h+1))) (rs : List (Entry p P.degree (h+1))) :
    gather P t r cs = some rs →
      rs.map Prod.fst = cs ∧
        ∀ e ∈ rs, ConductorRayCrossRow.run P t r e.1.exponent e.1.image e.1.rays = some e.2 := by
  induction cs generalizing rs with
  | nil =>
    intro h
    have he : [] = rs := Option.some.inj h
    subst rs
    simp
  | cons c cs ih =>
    cases hc : ConductorRayCrossRow.run P t r c.exponent c.image c.rays with
    | none => simp [gather,hc]
    | some row =>
      cases ht : gather P t r cs with
      | none => simp [gather,hc,ht]
      | some last =>
        intro h
        have hr : (c,row)::last = rs := by simpa [gather,hc,ht] using h
        subst rs
        obtain ⟨hl,hh⟩ := ih _ ht
        refine ⟨by simp [hl],?_⟩
        intro e he
        rw [List.mem_cons] at he
        rcases he with he | he
        · subst e
          exact hc
        · exact hh e he

/-- Row and column coordinates of the original bivariate monic basis:
    first the Hilbert power, then the nested cyclotomic power. -/
abbrev Coordinates (n d : Nat) := Fin n × Fin d
abbrev Width (n d rows : Nat) := max (max (n*d) (rows*(n*d))) 1

def index {n d rows : Nat} (i : Coordinates n d) : Fin (Width n d rows) :=
  Fin.castLE (le_trans (le_max_left _ _) (le_max_left _ _)) (finProdFinEquiv i)

def word {p n d rows : Nat} (x : Fin (Width n d rows) → ZMod p) : Hilbert p d n :=
  fun i j => x (index (rows := rows) (i,j))

def cycloBasis (p d : Nat) (i : Fin d) : Base p d :=
  fun j => if j=i then 1 else 0

/-- Multiply an existing emitted column by the actual cyclotomic basis
    power. The represented multiplication is reduced in the same k. -/
def entry {p n : Nat} (P : Packet p) (R : Row p P.degree n)
    (i j : Coordinates n P.degree) : ZMod p :=
  (cycloOps P).mul (cycloBasis p P.degree j.2) (R.columns j.1 i.1) i.2

/-- Stack each literal returned row block, then append only zero padding
    so the original square elimination routine can consume it. -/
def matrix {p n : Nat} (P : Packet p) (es : List (Entry p P.degree n)) :
    Matrix (Fin (Width n P.degree es.length)) (Fin (Width n P.degree es.length)) (ZMod p) :=
  Matrix.of fun i j =>
    if hi : i.val < es.length * (n * P.degree) then
      if hj : j.val < n * P.degree then
        let a : Fin es.length × Fin (n*P.degree) := finProdFinEquiv.symm ⟨i.val,hi⟩
        entry P (es.get a.1).2 (finProdFinEquiv.symm a.2) (finProdFinEquiv.symm ⟨j.val,hj⟩)
      else 0
    else 0

theorem matrix_entry {p n : Nat} (P : Packet p) (es : List (Entry p P.degree n))
    (a : Fin es.length) (i j : Coordinates n P.degree) :
    matrix P es (Fin.castLE (le_trans (le_max_right _ _) (le_max_left _ _))
        (finProdFinEquiv (a,finProdFinEquiv i))) (index (rows := es.length) j) =
      entry P (es.get a).2 i j := by
  unfold matrix index
  rw [Matrix.of_apply]
  have hi := (finProdFinEquiv (a,finProdFinEquiv i)).isLt
  have hj := (finProdFinEquiv j).isLt
  simp only [Fin.val_castLE,dite_eq_left hi,dite_eq_left hj]
  change entry P (es.get (finProdFinEquiv.symm (finProdFinEquiv (a,finProdFinEquiv i))).1).2
    (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv (a,finProdFinEquiv i))).2)
    (finProdFinEquiv.symm (finProdFinEquiv j)) = _
  simp

/-- Test the decoded word on the same quotient arithmetic and exact
    cross numerator, denominator and exponent as the emitter. -/
def rowCheck {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (e : Entry p P.degree (h+1)) (v : Hilbert p P.degree (h+1)) : Bool :=
  let o := hilbertOps P t
  let base := evalAt (cycloOps P) (hilbertTail P t) e.1.image
  let mark := constantVec (cycloOps P) (h+1) (fun j => P.mark[j.val])
  o.eq (residual o base e.2.numerator e.2.denominator (powerOps o mark e.1.exponent) v) o.zero

def passes {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (es : List (Entry p P.degree (h+1))) (v : Hilbert p P.degree (h+1)) : Bool :=
  !(hilbertOps P t).eq v (hilbertOps P t).zero && es.all (fun e => rowCheck P t e v)

theorem width_pos (n d rows : Nat) : 0 < Width n d rows :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)

/-- Eliminate once, decode in the original coordinates and return the
    first actual nullspace column meeting the checked quotient criteria.
    In particular a padding column is never accepted. -/
def solve {p h : Nat} [Fact p.Prime] (P : Packet p) (t : Fin (h+1) → ZMod p)
    (es : List (Entry p P.degree (h+1))) : Option (Hilbert p P.degree (h+1)) :=
  (buildFirstPassKernel (matrix P es) (width_pos _ _ _)).bind fun out =>
    (firstCertifiedTest (fun j : Fin (Width (h+1) P.degree es.length-out.pivots) =>
      passes P t es (word (rows := es.length) (out.nativeColumn j)) = true)
      (List.finRange _)).map (fun j => word (rows := es.length) (out.nativeColumn j))

theorem solve_exact {p h : Nat} [Fact p.Prime] (P : Packet p) (t : Fin (h+1) → ZMod p)
    (es : List (Entry p P.degree (h+1))) (v : Hilbert p P.degree (h+1)) :
    solve P t es = some v ↔
      ∃ (out : FirstPassKernel (ZMod p) (Width (h+1) P.degree es.length))
        (j : Fin (Width (h+1) P.degree es.length - out.pivots)),
        buildFirstPassKernel (matrix P es) (width_pos _ _ _) = some out ∧
          firstCertifiedTest (fun j => passes P t es (word (rows := es.length) (out.nativeColumn j)) = true)
            (List.finRange _) = some j ∧
          v = word (rows := es.length) (out.nativeColumn j) := by
  unfold solve
  cases ho : buildFirstPassKernel (matrix P es) (width_pos _ _ _) with
  | none => simp [Option.bind_none]
  | some out =>
    rw [Option.bind_some]
    constructor
    · intro he
      cases hj : firstCertifiedTest
          (fun j => passes P t es (word (rows := es.length) (out.nativeColumn j)) = true)
          (List.finRange _) with
      | none => rw [hj] at he; contradiction
      | some j =>
        rw [hj,Option.map_some,Option.some.injEq] at he
        exact ⟨out,j,rfl,hj,he.symm⟩
    · rintro ⟨other,j,he,hj,hv⟩
      cases he
      rw [hj,Option.map_some,hv]

theorem solve_checked {p h : Nat} [Fact p.Prime] (P : Packet p) (t : Fin (h+1) → ZMod p)
    (es : List (Entry p P.degree (h+1))) (v : Hilbert p P.degree (h+1))
    (hv : solve P t es = some v) :
    ∃ x : Fin (Width (h+1) P.degree es.length) → ZMod p,
      (matrix P es).mulVec x = 0 ∧ v = word (rows := es.length) x ∧ passes P t es v = true := by
  obtain ⟨out,j,ho,hj,rfl⟩ := (solve_exact P t es v).mp hv
  exact ⟨out.nativeColumn j,RiemannRoch.affineModular_native_mem _ _ out ho j,
    rfl,(firstCertifiedTest_sound _ _ hj).2⟩

theorem solve_exists_iff {p h : Nat} [Fact p.Prime] (P : Packet p) (t : Fin (h+1) → ZMod p)
    (es : List (Entry p P.degree (h+1))) :
    (∃ v, solve P t es = some v) ↔
      ∃ (out : FirstPassKernel (ZMod p) (Width (h+1) P.degree es.length))
        (j : Fin (Width (h+1) P.degree es.length - out.pivots)),
        buildFirstPassKernel (matrix P es) (width_pos _ _ _) = some out ∧
          passes P t es (word (rows := es.length) (out.nativeColumn j)) = true := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨out,j,ho,hj,_⟩ := (solve_exact P t es v).mp hv
    exact ⟨out,j,ho,(firstCertifiedTest_sound _ _ hj).2⟩
  · rintro ⟨out,j,ho,hj⟩
    obtain ⟨i,hi⟩ := firstCertifiedTest_complete
      (fun j => passes P t es (word (rows := es.length) (out.nativeColumn j)) = true)
      (List.finRange _) ⟨j,List.mem_finRange j,hj⟩
    exact ⟨_,(solve_exact P t es _).mpr ⟨out,i,ho,hi,rfl⟩⟩

/-- Only the original class cases are inputs. Preserve their exact
    emitted rows alongside the computed word. -/
def run {p h : Nat} [Fact p.Prime] (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (cs : List (Case p P.degree (h+1))) :
    Option (List (Entry p P.degree (h+1)) × Hilbert p P.degree (h+1)) := do
  let es ← gather P t r cs
  let v ← solve P t es
  pure (es,v)

theorem run_exact {p h : Nat} [Fact p.Prime] (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (cs : List (Case p P.degree (h+1))) (es : List (Entry p P.degree (h+1)))
    (v : Hilbert p P.degree (h+1)) :
    run P t r cs = some (es,v) ↔ gather P t r cs = some es ∧ solve P t es = some v := by
  unfold run
  cases hg : gather P t r cs with
  | none => simp
  | some ee =>
    change ((solve P t ee).bind fun y => some (ee,y)) = some (es,v) ↔ _
    cases hs : solve P t ee with
    | none => simp only [Option.bind_none,reduceCtorEq,Option.some.injEq,false_iff,
        not_and]; intro he; subst es; simp [hs]
    | some vv =>
      simp only [Option.bind_some,Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨rfl,hs⟩
      · rintro ⟨rfl,h⟩
        exact ⟨rfl,Option.some.inj (hs.symm.trans h)⟩

theorem rowCheck_read {p r h : Nat} [Fact p.Prime]
    (P : Packet p) (H : Authentic r P) (t : Fin (h+1) → ZMod p)
    (e : Entry p P.degree (h+1)) (v : Hilbert p P.degree (h+1))
    (hh : ConductorRayCrossRow.run P t r e.1.exponent e.1.image e.1.rays = some e.2)
    (hv : rowCheck P t e v = true) :
    letI : Fact (Irreducible P.modulus) := ⟨H.irreducible⟩
    let M := hilbertModel P H t
    ∃ hj : actionFlag (cycloOps P) (hilbertTail P t) e.1.image = true,
      let σ : AdjoinRoot (hilbertPoly P H t) →+* AdjoinRoot (hilbertPoly P H t) :=
        action (cycloModel P H) (Nat.succ_pos h) (hilbertTail P t) e.1.image hj
      let z := constantVec (cycloOps P) (h+1) (fun j => P.mark[j.val])
      M.read e.2.numerator * σ (M.read v) =
        (M.read z) ^ e.1.exponent * M.read e.2.denominator * M.read v := by
  let _ : Fact (Irreducible P.modulus) := ⟨H.irreducible⟩
  let M := hilbertModel P H t
  let c := cycloModel P H
  let o := hilbertOps P t
  obtain ⟨_,hj,_⟩ := (ConductorRayCrossRow.run_exact P t r e.1.exponent e.1.image e.1.rays e.2).mp hh
  refine ⟨hj,?_⟩
  let σ : AdjoinRoot (hilbertPoly P H t) →+* AdjoinRoot (hilbertPoly P H t) :=
    action c (Nat.succ_pos h) (hilbertTail P t) e.1.image hj
  let base := evalAt (cycloOps P) (hilbertTail P t) e.1.image
  let z := constantVec (cycloOps P) (h+1) (fun j => P.mark[j.val])
  change M.read e.2.numerator * σ (M.read v) =
    (M.read z)^e.1.exponent * M.read e.2.denominator * M.read v
  change o.eq (residual o base e.2.numerator e.2.denominator
    (powerOps o z e.1.exponent) v) o.zero = true at hv
  have ht := (M.eq_spec _ _).mp hv
  have hbase (w : Hilbert p P.degree (h+1)) : M.read (base w) = σ (M.read w) :=
    read_action c (Nat.succ_pos h) (hilbertTail P t) e.1.image w hj
  rw [residual_read M base σ hbase,powerOps_read M,M.zero_spec] at ht
  exact sub_eq_zero.mp ht

theorem run_sound {p r h : Nat} [Fact p.Prime]
    (P : Packet p) (H : Authentic r P) (t : Fin (h+1) → ZMod p)
    (cs : List (Case p P.degree (h+1))) (es : List (Entry p P.degree (h+1)))
    (v : Hilbert p P.degree (h+1)) (hv : run P t r cs = some (es,v)) :
    letI : Fact (Irreducible P.modulus) := ⟨H.irreducible⟩
    let M := hilbertModel P H t
    M.read v ≠ 0 ∧ es.map Prod.fst = cs ∧
    ∀ e ∈ es, ConductorRayCrossRow.run P t r e.1.exponent e.1.image e.1.rays = some e.2 ∧
      ∃ hj : actionFlag (cycloOps P) (hilbertTail P t) e.1.image = true,
        let σ : AdjoinRoot (hilbertPoly P H t) →+* AdjoinRoot (hilbertPoly P H t) :=
        action (cycloModel P H) (Nat.succ_pos h) (hilbertTail P t) e.1.image hj
        let z := constantVec (cycloOps P) (h+1) (fun j => P.mark[j.val])
        M.read e.2.numerator * σ (M.read v) =
          (M.read z)^e.1.exponent * M.read e.2.denominator * M.read v := by
  let _ : Fact (Irreducible P.modulus) := ⟨H.irreducible⟩
  let M := hilbertModel P H t
  obtain ⟨hg,hs⟩ := (run_exact P t r cs es v).mp hv
  obtain ⟨hl,he⟩ := gather_sound P t r cs es hg
  obtain ⟨_,_,_,hp⟩ := solve_checked P t es v hs
  obtain ⟨hn,ha⟩ := Bool.and_eq_true_iff.mp hp
  refine ⟨?_,hl,?_⟩
  · intro h0
    have hg : (hilbertOps P t).eq v (hilbertOps P t).zero = true :=
      (M.eq_spec _ _).mpr (h0.trans M.zero_spec.symm)
    simp [hg] at hn
  · intro e hm
    exact ⟨he e hm,rowCheck_read P H t e v (he e hm) (List.all_eq_true.mp ha e hm)⟩

end PrimeFieldFactorization.ConductorRayCrossKernel
