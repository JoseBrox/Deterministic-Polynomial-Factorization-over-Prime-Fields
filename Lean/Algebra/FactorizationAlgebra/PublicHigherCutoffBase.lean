import FactorizationAlgebra.PublicHigherCutoffProduct

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffBase

open PublicHigherNormalizeRows (Row)
open PublicHigherCutoffOperands (Work)
open UnaryIndexTape (ready)

private def twenty : FixedSignedCarry 20 := ⟨41,by decide⟩

inductive LocalPhase where
  | scan (carry : FixedSignedCarry 20)
  | flush (carry : FixedSignedCarry 20) (remaining : Fin 5)
  | rewind (phase : FlatBaseWipeLanePhase)

structure Local where
  phase : LocalPhase
  pair : BaseBitPair

/-- Write each computed bit over the product. Once it is exhausted,
five more paid columns drain the finite carry without wrapping. -/
def localTick (s : Local) : Local × List Bool :=
  let p := s.pair
  ((match s.phase with
    | .scan r =>
        if (p false).current then
          let a := fixedSignedColumn r (p true).current false
          ⟨.scan a.2,wordBitMove p (wordBitCode a.1) .right⟩
        else ⟨.flush r 4,p⟩
    | .flush r i =>
        let a := fixedSignedColumn r false false
        let z := wordBitMove p (wordBitCode a.1) .right
        if h : i.val = 0 then ⟨.rewind .rewindStart,z⟩
        else ⟨.flush a.2 ⟨i.val-1,by omega⟩,z⟩
    | .rewind q =>
        let a := (flatBaseWipeLaneTick ⟨q,p⟩).1
        ⟨.rewind a.phase,a.pair⟩),[])

private theorem join {s z r : Local} {i j : ℕ}
    (hi : execute localTick i s = (z,[])) (hj : execute localTick j z = (r,[])) :
    execute localTick (i+j) s = (r,[]) := by rw [execute_add,hi]; exact hj

private theorem scan_exact (a : BaseBitPair) (past xs : List Bool) (r : FixedSignedCarry 20)
    (V : WordBitView a ⟨past,xs⟩) :
    let z := fixedSignedScan xs [] r
    ∃ b, execute localTick (xs.length+1) ⟨.scan r,a⟩ = (⟨.flush z.2 4,b⟩,[]) ∧
      WordBitView b ⟨z.1.reverse++past,[]⟩ := by
  induction xs generalizing a past r with
  | nil =>
      exact ⟨a,by simp [fixedSignedScan,execute,localTick,V.current false,wordBitRead],V⟩
  | cons x xs ih =>
      let z := fixedSignedColumn r x false
      let p := wordBitMove a (wordBitCode z.1) .right
      have hStep : localTick ⟨.scan r,a⟩ = (⟨.scan z.2,p⟩,[]) := by
        simp [localTick,V.current false,V.current true,wordBitRead,wordBitCode,z,p]
      obtain ⟨b,hb,hV⟩ := ih p (z.1::past) z.2 (wordBitView_writeRight a ⟨past,x::xs⟩ z.1 V)
      refine ⟨b,?_,?_⟩
      · rw [show (x::xs).length+1 = (xs.length+1)+1 by rfl,execute.eq_2,hStep]
        exact hb
      · simpa only [fixedSignedScan,List.headD_nil,List.tail_nil,List.reverse_cons,List.append_assoc,
          List.singleton_append,z] using hV

private theorem flush_exact (a : BaseBitPair) (past : List Bool) (r : FixedSignedCarry 20)
    (n : ℕ) (hn : n < 5) (V : WordBitView a ⟨past,[]⟩) :
    let z := fixedSignedScan (List.replicate (n+1) false) [] r
    ∃ b, execute localTick (n+1) ⟨.flush r ⟨n,hn⟩,a⟩ = (⟨.rewind .rewindStart,b⟩,[]) ∧
      WordBitView b ⟨z.1.reverse++past,[]⟩ := by
  induction n generalizing a past r with
  | zero =>
      let z := fixedSignedColumn r false false
      exact ⟨wordBitMove a (wordBitCode z.1) .right,rfl,wordBitView_writeRight a ⟨past,[]⟩ z.1 V⟩
  | succ n ih =>
      let z := fixedSignedColumn r false false
      let p := wordBitMove a (wordBitCode z.1) .right
      have hp : n < 5 := by omega
      have hStep : localTick ⟨.flush r ⟨n+1,hn⟩,a⟩ = (⟨.flush z.2 ⟨n,hp⟩,p⟩,[]) := by
        simp [localTick,z,p]
      obtain ⟨b,hb,hV⟩ := ih p (z.1::past) z.2 hp (wordBitView_writeRight a ⟨past,[]⟩ z.1 V)
      refine ⟨b,?_,?_⟩
      · rw [show n.succ+1 = (n+1)+1 by rfl,execute.eq_2,hStep]
        exact hb
      · change WordBitView b ⟨(z.1 ::
          (fixedSignedScan (List.replicate (n+1) false) [] z.2).1).reverse ++ past,[]⟩
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hV

private theorem rewind_lift (a : FlatBaseWipeLane) (n : ℕ) :
    execute localTick n ⟨.rewind a.phase,a.pair⟩ =
      let z := execute flatBaseWipeLaneTick n a
      (⟨.rewind z.1.phase,z.1.pair⟩,z.2) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
      let s := (flatBaseWipeLaneTick a).1
      have H : localTick ⟨.rewind a.phase,a.pair⟩ = (⟨.rewind s.phase,s.pair⟩,[]) := by cases a; rfl
      have E : flatBaseWipeLaneTick a = (s,[]) := rfl
      simp only [execute.eq_2,H,E,ih,List.nil_append]

private theorem scan_append (xs ys : List Bool) (r : FixedSignedCarry 20) :
    fixedSignedScan (xs++ys) [] r =
      let a := fixedSignedScan xs [] r
      let b := fixedSignedScan ys [] a.2
      (a.1++b.1,b.2) := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,fixedSignedScan,List.headD_nil,List.tail_nil,ih]

private theorem nonnegative_column :
    ∀ (r : FixedSignedCarry 20) (a : Bool), 0 ≤ fixedCarryValue r →
      0 ≤ fixedCarryValue (fixedSignedColumn r a false).2 := by decide

private theorem nonnegative_scan (xs : List Bool) (r : FixedSignedCarry 20) (hr : 0 ≤ fixedCarryValue r) :
    0 ≤ fixedCarryValue (fixedSignedScan xs [] r).2 := by
  induction xs generalizing r with
  | nil => exact hr
  | cons a xs ih => exact ih _ (nonnegative_column r a hr)

private theorem drain :
    ∀ r : FixedSignedCarry 20, 0 ≤ fixedCarryValue r →
      fixedCarryValue (fixedSignedScan (List.replicate 5 false) [] r).2 = 0 := by decide

private theorem pad_value (xs : List Bool) (k : ℕ) :
    represented id (xs++List.replicate k false) = represented id xs := by
  induction xs with
  | nil =>
      simp only [List.nil_append,represented]
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ,represented,bitN,ih]
  | cons a xs ih => simp only [List.cons_append,represented,ih]

def baseBits (xs : List Bool) : List Bool :=
  (fixedSignedScan (xs++List.replicate 5 false) [] twenty).1

/-- The five paid flush cells are part of the represented base word's physical extent. -/
theorem baseBits_length (xs : List Bool) : (baseBits xs).length = xs.length+5 := by
  have H (as : List Bool) (r : FixedSignedCarry 20) : (fixedSignedScan as [] r).1.length = as.length := by
    induction as generalizing r with
    | nil => rfl
    | cons a as ih => simp only [fixedSignedScan,List.headD_nil,List.tail_nil,List.length_cons,ih]
  simp only [baseBits,H,List.length_append,List.length_replicate]

theorem baseBits_value (xs : List Bool) : represented id (baseBits xs) = represented id xs+20 := by
  have E := fixedSignedScanValue (xs++List.replicate 5 false) [] twenty
  have H := drain (fixedSignedScan xs [] twenty).2 (nonnegative_scan xs twenty (by decide))
  have Z : fixedCarryValue (fixedSignedScan (xs++List.replicate 5 false) [] twenty).2 = 0 := by
    rw [scan_append]
    exact H
  simp only [List.take_nil] at E
  change (represented id (baseBits xs) : Int) +
       (2 : Int)^(xs++List.replicate 5 false).length * fixedCarryValue (fixedSignedScan (xs++List.replicate 5 false) [] twenty).2 =
       (represented id (xs++List.replicate 5 false) : Int) + 20*0 + fixedCarryValue twenty at E
  rw [Z,pad_value,show fixedCarryValue twenty = 20 by decide] at E
  omega

/-- The extra high bits are written on the original product lane. The
read-only rewind charges the actual left-blank probe and right return. -/
theorem local_exact (a : BaseBitPair) (xs : List Bool) (V : WordBitView a ⟨[],xs⟩) :
    ∃ b, execute localTick (2*xs.length+13) ⟨.scan twenty,a⟩ = (⟨.rewind .ready,b⟩,[]) ∧
      WordBitView b ⟨[],baseBits xs⟩ := by
  let z := fixedSignedScan xs [] twenty
  let u := fixedSignedScan (List.replicate 5 false) [] z.2
  obtain ⟨p,hp,H⟩ := scan_exact a [] xs twenty V
  simp only [List.append_nil] at H
  obtain ⟨q,hq,Q⟩ := flush_exact p z.1.reverse z.2 4 (by decide) H
  have Q' : WordBitView q ⟨(baseBits xs).reverse,[]⟩ := by
    simpa only [baseBits,scan_append,List.reverse_append,z,u] using Q
  obtain ⟨b,hb,B⟩ := flatBaseWipeRewindRun q (baseBits xs).reverse Q'
  have len := baseBits_length xs
  simp only [List.length_reverse,len,List.reverse_reverse] at hb B
  have hh := rewind_lift ⟨.rewindStart,q⟩ (xs.length+5+2)
  rw [hb] at hh
  refine ⟨b,?_,B⟩
  have run := join (join hp hq) hh
  simpa only [show xs.length+1+(4+1)+(xs.length+5+2) = 2*xs.length+13 by omega] using run

theorem base_twelve_value : represented id (baseBits [false,false,true,true]) = 32 := by
  rw [baseBits_value]
  decide

private def install {k : ℕ} (b : WiredSchoolbookState k (Fin 6)) (p : BaseBitPair) :
    WiredSchoolbookState k (Fin 6) := {b with bank := Function.update b.bank 2 p}

@[simp] private theorem install_get {k : ℕ} (b : WiredSchoolbookState k (Fin 6)) (p : BaseBitPair) :
    (install b p).bank 2 = p := by simp [install]
@[simp] private theorem install_self {k : ℕ} (b : WiredSchoolbookState k (Fin 6)) :
    install b (b.bank 2) = b := by simp [install]
@[simp] private theorem install_twice {k : ℕ} (b : WiredSchoolbookState k (Fin 6)) (p q : BaseBitPair) :
    install (install b p) q = install b q := by simp [install,Function.update_idem]

inductive State (k : ℕ) where
  | prior (s : PublicHigherCutoffProduct.State k)
  | adding (r : Row) (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6)) (q : LocalPhase)

private def previous {k : ℕ} : PublicHigherCutoffProduct.State k →
    Option (Row × UnaryIndexTape.State × UnaryIndexTape.State × WiredSchoolbookState k (Fin 6))
  | .running r d w b =>
      match b.phase with
      | .wipe .ready _ => some (r,d,w,b)
      | _ => none
  | _ => none

def tick {k : ℕ} : State k → State k × List Bool
  | .prior s =>
      match previous s with
      | some (r,d,w,b) => (.adding r d w b (.scan twenty),[])
      | none =>
          let a := PublicHigherCutoffProduct.tick s
          (.prior a.1,a.2)
  | .adding r d w b q =>
      let a := localTick ⟨q,b.bank 2⟩
      (.adding r d w (install b a.1.pair) a.1.phase,a.2)

private theorem adding_exact {k : ℕ} (n : ℕ) (r : Row) (d w : UnaryIndexTape.State)
    (b : WiredSchoolbookState k (Fin 6)) (q : LocalPhase) :
    execute tick n (.adding r d w b q) =
      let a := execute localTick n ⟨q,b.bank 2⟩
      (.adding r d w (install b a.1.pair) a.1.phase,a.2) := by
  induction n generalizing b q with
  | zero => simp [execute]
  | succ n ih => simp only [execute.eq_2,tick,ih,install_get,install_twice]

private theorem ready_prior {k : ℕ} (s : PublicHigherCutoffProduct.State k) (t : ℕ)
    (r : Row) (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6))
    (lanes : Fin 4 → FlatBaseWipeLanePhase) (hb : b.phase = .wipe .ready lanes)
    (H : execute PublicHigherCutoffProduct.tick t s =
      (.running r d w b,(execute PublicHigherCutoffProduct.tick t s).2)) :
    ∃ j ≤ t+1, execute tick j (.prior s) =
      (.adding r d w b (.scan twenty),(execute PublicHigherCutoffProduct.tick t s).2) := by
  induction t generalizing s with
  | zero =>
      simp only [execute.eq_1,Prod.mk.injEq,and_true] at H
      subst s
      exact ⟨1,by omega,by simp [execute,tick,previous,hb]⟩
  | succ t ih =>
      cases P : previous s with
      | some q =>
          obtain ⟨r₀,d₀,w₀,b₀⟩ := q
          have E : s = .running r₀ d₀ w₀ b₀ ∧ ∃ q, b₀.phase = .wipe .ready q := by
            cases s with
            | prior a => simp [previous] at P
            | running rr dd ww bb =>
                cases eq : bb.phase with
                | wipe ph lanes =>
                    cases eq' : ph with
                    | ready =>
                        simp only [previous,eq,eq',Option.some.injEq,Prod.mk.injEq] at P
                        obtain ⟨rfl,rfl,rfl,rfl⟩ := P
                        exact ⟨rfl,⟨lanes,by simpa only [eq'] using eq⟩⟩
                    | _ => simp [previous,eq,eq'] at P
                | _ => simp [previous,eq] at P
          obtain ⟨E,q,hq⟩ := E
          subst s
          have hop : wiredSchoolbookTick PublicHigherCutoffProduct.wiring b₀ = (b₀,[]) :=
            wiredSchoolbookReadyIdle _ _ q hq
          have O (i : ℕ) : execute PublicHigherCutoffProduct.tick i (.running r₀ d₀ w₀ b₀) =
              (.running r₀ d₀ w₀ b₀,[]) := by
            induction i with
            | zero => rfl
            | succ i ih => simp only [execute.eq_2,PublicHigherCutoffProduct.tick,hop,ih,List.nil_append]
          rw [O] at H ⊢
          obtain ⟨rfl,rfl,rfl,rfl⟩ := PublicHigherCutoffProduct.State.running.inj (congrArg Prod.fst H)
          exact ⟨1,by omega,by simp [execute,tick,previous,hb]⟩
      | none =>
          let a := PublicHigherCutoffProduct.tick s
          have J : (execute PublicHigherCutoffProduct.tick t a.1).1 = .running r d w b := congrArg Prod.fst H
          obtain ⟨j,hj,K⟩ := ih a.1 (Prod.ext J rfl)
          refine ⟨j+1,by omega,?_⟩
          simp only [a] at K
          simp only [execute.eq_2,tick,P,K]

/-- Compose with the first reached, actually finished product. All
other lanes are parked, and the original frame and counters are the
same state components before and after the addition. -/
theorem from_product {k : ℕ} (s : PublicHigherCutoffProduct.State k) (t : ℕ)
    (r : Row) (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6))
    (xs out : List Bool) (P : ∃ lanes, b.phase = .wipe .ready lanes)
    (V : WordBitView (b.bank 2) ⟨[],xs⟩)
    (H : ChargedSegment PublicHigherCutoffProduct.tick s (.running r d w b) out t) :
    ∃ z, WordBitView (z.bank 2) ⟨[],baseBits xs⟩ ∧
      (∀ j, j ≠ 2 → z.bank j = b.bank j) ∧ z.phase = b.phase ∧ z.stack = b.stack ∧ z.depth = b.depth ∧
      ChargedSegment tick (.prior s) (.adding r d w z (.rewind .ready)) out (t+(2*xs.length+14)) := by
  obtain ⟨q,hq⟩ := P
  obtain ⟨i,hi,hrun⟩ := H
  have H' : execute PublicHigherCutoffProduct.tick i s =
      (.running r d w b,(execute PublicHigherCutoffProduct.tick i s).2) := by rw [hrun]
  obtain ⟨j,hj,hPrior⟩ := ready_prior s i r d w b q hq H'
  rw [hrun] at hPrior
  obtain ⟨a,hA,V'⟩ := local_exact (b.bank 2) xs V
  refine ⟨install b a,by simpa only [install_get] using V',
    fun j hj => by simp [install,Function.update_of_ne hj],rfl,rfl,rfl,j+(2*xs.length+13),by omega,?_⟩
  rw [execute_add,hPrior]
  simp only [adding_exact,hA,List.append_nil]

section Raw

open PublicHigherNormalizeRows (packetResult fixedRaw rowBudget)
open ResultReissue (exponentFold)
variable {p k : ℕ} [Fact p.Prime]

def fromRaw (p : ℕ) (src : List Bool) (a b : BaseBitPair) (w : Work k) : State k :=
  .prior (PublicHigherCutoffProduct.fromRaw p src a b w)

/-- The actual raw higher path now reaches the cutoff base, with no
integer packet supplied for either the product or the addition. -/
theorem raw_cutoff_base (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead ≠ 0)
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
      WordBitView (z.bank 2) ⟨[],baseBits (flatBaseMixedProduct xs ys)⟩ ∧
      represented id (baseBits (flatBaseMixedProduct xs ys)) =
        20+(pre.length+1)*PublicNonmonicPowerIngress.mountedWidth p ∧
      (∀ j : Fin 3, WordBitView (z.bank (Fin.natAdd 3 j)) ⟨[],[]⟩) ∧
      z.stack = w.stack ∧ z.depth = w.depth ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre lead).flatten a b w)
        (.adding r (ready [] xs) (ready [] ys) z (.rewind .ready)) out
        (rowBudget pre lead e+6*pre.length+6+(6*PublicNonmonicPowerIngress.mountedWidth p-1)
          +(2*(xs.length+ys.length)+9)+1+flatBaseMixedPhysicalBudget xs.length ys.length
          +(2*(flatBaseMixedProduct xs ys).length+14)) := by
  obtain ⟨e,r,out,xs,ys,seed,he,hlen,hf,ho,hp,hx,hy,hQ,hX,hY,hProd,hVal,hB,hStack,hDepth,V⟩ :=
    PublicHigherCutoffProduct.raw_cutoff_product pre lead h hl a b w X Y B
  obtain ⟨z,hZ,hOff,hPhase,hSt,hDe,K⟩ := from_product _ _ r (ready [] xs) (ready [] ys) seed _ out hQ hProd V
  have P : ∃ lanes, z.phase = .wipe .ready lanes := hPhase.symm ▸ hQ
  have VX : WordBitView (z.bank 0) ⟨[],xs⟩ := by rw [hOff 0 (by decide)]; exact hX
  have VY : WordBitView (z.bank 1) ⟨[],ys⟩ := by rw [hOff 1 (by decide)]; exact hY
  have WB (j : Fin 3) : WordBitView (z.bank (Fin.natAdd 3 j)) ⟨[],[]⟩ := by
    have H : Fin.natAdd 3 j ≠ (2 : Fin 6) := by
      intro q
      have e := congrArg Fin.val q
      change 3+j.val = 2 at e
      omega
    rw [hOff _ H]
    exact hB j
  have val := baseBits_value (flatBaseMixedProduct xs ys)
  rw [hVal,Nat.add_comm ((pre.length+1)*PublicNonmonicPowerIngress.mountedWidth p) 20] at val
  exact ⟨e,r,out,xs,ys,z,he,hlen,hf,ho,hp,hx,hy,P,VX,VY,hZ,val,WB,hSt.trans hStack,hDe.trans hDepth,K⟩

end Raw
end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffBase
