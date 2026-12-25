import FactorizationAlgebra.PublicHigherCutoffOperands

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffProduct

open PublicHigherNormalizeRows (Row)
open PublicHigherCutoffOperands (Work)
open UnaryIndexTape (ready)

def wiring : Fin 6 ↪ Fin 6 := Function.Embedding.refl _

inductive State (k : ℕ) where
  | prior (s : PublicHigherCutoffOperands.State k)
  | running (r : Row) (degree width : UnaryIndexTape.State) (schoolbook : WiredSchoolbookState k (Fin 6))

private def previous {k : ℕ} : PublicHigherCutoffOperands.State k →
    Option (Row × UnaryIndexTape.State × UnaryIndexTape.State × WiredSchoolbookState k (Fin 6))
  | .mounted r d w s => some (r,d,w,s)
  | _ => none

/-- Only the control changes at admission. Run the existing unsigned
six-pair multiplier on exactly the seed bank previously reached. -/
def tick {k : ℕ} : State k → State k × List Bool
  | .prior s =>
      match previous s with
      | some (r,d,w,s) => (.running r d w s,[])
      | none =>
          let a := PublicHigherCutoffOperands.tick s
          (.prior a.1,a.2)
  | .running r d w s =>
      let a := wiredSchoolbookTick wiring s
      (.running r d w a.1,a.2)

private theorem mounted_prior {k : ℕ} (s : PublicHigherCutoffOperands.State k) (t : ℕ)
    (r : Row) (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6))
    (H : execute PublicHigherCutoffOperands.tick t s =
      (.mounted r d w b,(execute PublicHigherCutoffOperands.tick t s).2)) :
    ∃ j ≤ t+1, execute tick j (.prior s) =
      (.running r d w b,(execute PublicHigherCutoffOperands.tick t s).2) := by
  induction t generalizing s with
  | zero =>
      simp only [execute.eq_1,Prod.mk.injEq,and_true] at H
      subst s
      exact ⟨1,by omega,rfl⟩
  | succ t ih =>
      cases P : previous s with
      | some z =>
          obtain ⟨r₀,d₀,w₀,b₀⟩ := z
          have E : s = .mounted r₀ d₀ w₀ b₀ := by
            cases s <;> simp only [previous,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at P
            obtain ⟨rfl,rfl,rfl,rfl⟩ := P
            rfl
          subst s
          have O (i : ℕ) : execute PublicHigherCutoffOperands.tick i (.mounted r₀ d₀ w₀ b₀) =
              (.mounted r₀ d₀ w₀ b₀,[]) := by
            induction i with
            | zero => rfl
            | succ i ih => simp only [execute.eq_2,PublicHigherCutoffOperands.tick,ih,List.nil_append]
          rw [O] at H ⊢
          obtain ⟨rfl,rfl,rfl,rfl⟩ := PublicHigherCutoffOperands.State.mounted.inj (congrArg Prod.fst H)
          exact ⟨1,by omega,rfl⟩
      | none =>
          let a := PublicHigherCutoffOperands.tick s
          have J : (execute PublicHigherCutoffOperands.tick t a.1).1 = .mounted r d w b := congrArg Prod.fst H
          obtain ⟨j,hj,K⟩ := ih a.1 (Prod.ext J rfl)
          refine ⟨j+1,by omega,?_⟩
          simp only [a] at K
          simp only [execute.eq_2,tick,P,K]

private theorem running_exact {k : ℕ} (t : ℕ) (r : Row) (d w : UnaryIndexTape.State)
    (b : WiredSchoolbookState k (Fin 6)) :
    execute tick t (.running r d w b) =
      let a := execute (wiredSchoolbookTick wiring) t b
      (.running r d w a.1,a.2) := by
  induction t generalizing b with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,tick,ih]

theorem represented_counter (xs : List Bool) :
    represented id xs = UnaryIndexTape.value xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [represented,bitN,UnaryIndexTape.value,ih]

/-- Compose the executed inlet and the existing unsigned product. The
first receipt is for this actual reached bank, not a separately mounted
or modular product. The original size counters and row stay parked. -/
theorem from_operands {k : ℕ} (s : PublicHigherCutoffOperands.State k) (t : ℕ)
    (r : Row) (xs ys out : List Bool) (b : WiredSchoolbookState k (Fin 6))
    (H : ChargedSegment PublicHigherCutoffOperands.tick s (.mounted r (ready [] xs) (ready [] ys) b) out t)
    (Q : b.phase = .seed .left)
    (X : WordBitView (b.bank 0) ⟨[],xs⟩) (Y : WordBitView (b.bank 1) ⟨[],ys⟩)
    (B : ∀ j : Fin 4, WordBitView (b.bank (Fin.natAdd 2 j)) ⟨[],[]⟩) :
    ∃ z, WiredSchoolbookReceipt wiring b z xs ys ∧
      ChargedSegment tick (.prior s) (.running r (ready [] xs) (ready [] ys) z) out
        (t+1+flatBaseMixedPhysicalBudget xs.length ys.length) := by
  obtain ⟨i,hi,hrun⟩ := H
  have H' : execute PublicHigherCutoffOperands.tick i s =
      (.mounted r (ready [] xs) (ready [] ys) b,(execute PublicHigherCutoffOperands.tick i s).2) := by rw [hrun]
  obtain ⟨j,hj,hPrior⟩ := mounted_prior s i r (ready [] xs) (ready [] ys) b H'
  rw [hrun] at hPrior
  obtain ⟨z,V⟩ := mountedWiredSchoolbookProduct wiring b xs ys Q X Y B
  obtain ⟨u,hu,hMul⟩ := V.steps
  refine ⟨z,V,j+u,by omega,?_⟩
  simp only [execute_add,hPrior,running_exact,hMul,List.append_nil]

section Raw

open PublicHigherNormalizeRows (packetResult fixedRaw rowBudget)
open ResultReissue (exponentFold)
variable {p k : ℕ} [Fact p.Prime]

def fromRaw (p : ℕ) (src : List Bool) (a b : BaseBitPair) (w : Work k) : State k :=
  .prior (PublicHigherCutoffOperands.fromRaw p src a b w)

/-- The cutoff sizing product uses the two actually measured factors.
This proves their exact integer product, not the subsequent +20 or
cutoff comparison. -/
theorem raw_cutoff_product (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (a b : BaseBitPair) (w : Work k) (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    ∃ (e : List Bool) (r : Row) (out xs ys : List Bool) (z : WiredSchoolbookState k (Fin 6)),
      exponentFold e 0 = p-2 ∧ e.length = PublicNonmonicPowerIngress.mountedWidth p ∧
      r.fixed = fixedRaw pre lead e ∧ r.output = ⟨[],packetResult pre lead⟩ ∧
      r.frame.modulus = ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      UnaryIndexTape.value xs = pre.length+1 ∧
      UnaryIndexTape.value ys = PublicNonmonicPowerIngress.mountedWidth p ∧
      (∃ lanes, z.phase = .wipe .ready lanes) ∧
      WordBitView (z.bank 0) ⟨[],xs⟩ ∧ WordBitView (z.bank 1) ⟨[],ys⟩ ∧
      WordBitView (z.bank 2) ⟨[],flatBaseMixedProduct xs ys⟩ ∧
      represented id (flatBaseMixedProduct xs ys) = (pre.length+1)*PublicNonmonicPowerIngress.mountedWidth p ∧
      (∀ j : Fin 3, WordBitView (z.bank (Fin.natAdd 3 j)) ⟨[],[]⟩) ∧
      z.stack = w.stack ∧ z.depth = w.depth ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre lead).flatten a b w)
        (.running r (ready [] xs) (ready [] ys) z) out
        (rowBudget pre lead e+6*pre.length+6+(6*PublicNonmonicPowerIngress.mountedWidth p-1)
          +(2*(xs.length+ys.length)+9)+1+flatBaseMixedPhysicalBudget xs.length ys.length) := by
  obtain ⟨e,r,out,xs,ys,seed,he,hlen,hf,ho,hp,hx,hy,hQ,hX,hY,hB,hStack,hDepth,V⟩ :=
    PublicHigherCutoffOperands.raw_cutoff_operand_seed pre lead h hl a b w X Y B
  obtain ⟨z,M,J⟩ := from_operands _ _ r xs ys out seed V hQ hX hY hB
  have val := M.value
  rw [represented_counter xs,represented_counter ys,hx,hy] at val
  exact ⟨e,r,out,xs,ys,z,he,hlen,hf,ho,hp,hx,hy,M.phase,M.left,M.right,M.product,val,M.clean,
    M.stack.trans hStack,M.depth.trans hDepth,J⟩

end Raw
end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffProduct
