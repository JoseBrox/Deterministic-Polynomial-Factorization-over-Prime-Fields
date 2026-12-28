import CSLibDenseWarmReset

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.ColdFinalRelay

open Turing ColdSecondRelay

/- Source-only sibling for e772 + d3f. The reset-ready state below is literal.
   The next paid row is the serializer's first row on that same bank. -/

private abbrev WarmSquareSerialTag₃ (k : Nat) (hk : 0<k) :=
  WarmResetPhase₃ k hk ⊕ WarmSerialPhase₃

private def warmSquareSerialMachine₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :
    FixedBitMultitape (WarmSquareSerialTag₃ k hk) (tapes₃ k+1) where
  controlFinite := by
    let : Finite (WarmResetPhase₃ k hk) := (warmResetMachine₃ hk Hk).controlFinite
    infer_instance
  transition q h :=
    let serial := fun p =>
      ((warmSerialMachine₃ k none).transition p h).map fun (t,row) => (.inr t,row)
    match q with
    | .inl r =>
      match (warmResetMachine₃ hk Hk).transition r h with
      | some (t,row) => some (.inl t,row)
      | none =>
        match r with
        | .inr .resetReady => serial warmSerialStart₃
        | _ => none
    | .inr p => serial p

private theorem warmSquareSerial_readyRow₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (h : Fin (tapes₃ k+1) → Bool) :
    (warmSquareSerialMachine₃ hk Hk).transition (.inl (.inr .resetReady)) h =
      ((warmSerialMachine₃ k none).transition warmSerialStart₃ h).map
        (fun (t,row) => (.inr t,row)) := rfl

private theorem warmSquareSerial_sameRow {Q U : Type} {N : Nat}
    {A : FixedBitMultitape Q N} {M : FixedBitMultitape U N}
    {q : Q} {u u' : U} {b : Fin N → Tape Bool} {out : FixedBitMultitape.Config Q N}
    (Rows : ∀ r row, A.transition q (fun j => (b j).head)=some (r,row) →
      r=out.1 → M.transition u (fun j => (b j).head)=some (u',row))
    (E : A.step (q,b)=some out) : M.step (u,b)=some (u',out.2) := by
  unfold FixedBitMultitape.step at E ⊢
  cases H : A.transition q (fun j => (b j).head) with
  | none => rw [H] at E; cases E
  | some t =>
    rcases t with ⟨r,row⟩
    rw [H] at E
    cases E
    simp only [Rows r row H rfl,Option.map_some]

private theorem warmSquareSerial_rightStep₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    {u v : FixedBitMultitape.Config WarmSerialPhase₃ (tapes₃ k+1)}
    (E : (warmSerialMachine₃ k none).step u=some v) :
    (warmSquareSerialMachine₃ hk Hk).step (.inr u.1,u.2)=some (.inr v.1,v.2) := by
  rcases u with ⟨q,b⟩
  let S := warmSerialMachine₃ k none
  apply warmSquareSerial_sameRow (A:=S) (q:=q) (out:=v) ?_ E
  intro t row H R
  change (S.transition q (fun j => (b j).head)).map
    (fun (tag,act) => (Sum.inr tag,act))=some (Sum.inr v.1,row)
  simp only [H,R,Option.map_some]

private abbrev WarmSquareSerialLive {Q : Type} {N : Nat} (M : FixedBitMultitape Q N)
    (n : Nat) (s z : FixedBitMultitape.Config Q N) : Prop :=
  M.run n s=z ∧ ∀ j<n, M.step (M.run j s)≠none

private theorem warmSquareSerial_lift {Q U : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (M : FixedBitMultitape U N) (tag : Q → U)
    (Lift : ∀ {s z}, A.step s=some z → M.step (tag s.1,s.2)=some (tag z.1,z.2))
    (n : Nat) (s : FixedBitMultitape.Config Q N)
    (L : ∀ j<n, A.step (A.run j s)≠none) :
    WarmSquareSerialLive M n (tag s.1,s.2) (tag (A.run n s).1,(A.run n s).2) := by
  induction n generalizing s with
  | zero => exact ⟨rfl,fun _ J => (Nat.not_lt_zero _ J).elim⟩
  | succ n ih =>
    cases E : A.step s with
    | none => exact (L 0 (Nat.zero_lt_succ n) E).elim
    | some u =>
      have Next : ∀ j<n, A.step (A.run j u)≠none := by
        intro j J
        simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some] using
          L (j+1) (Nat.succ_lt_succ J)
      have V := ih u Next
      have ME := Lift E
      refine ⟨?_,?_⟩
      · simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,E,ME,Option.getD_some] using V.1
      · intro j J
        cases j with
        | zero =>
          change M.step (tag s.1,s.2)≠none
          rw [ME]
          exact Option.some_ne_none _
        | succ j =>
          simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,ME,Option.getD_some] using
            V.2 j (Nat.lt_of_succ_lt_succ J)

private theorem warmSquareSerial_join {Q : Type} {N : Nat} (M : FixedBitMultitape Q N)
    {i j : Nat} {a b c : FixedBitMultitape.Config Q N}
    (L : WarmSquareSerialLive M i a b) (R : WarmSquareSerialLive M j b c) :
    WarmSquareSerialLive M (i+j) a c := by
  refine ⟨by rw [FixedBitMultitape.run_add,L.1,R.1],?_⟩
  intro l B
  by_cases H : l < i
  · exact L.2 l H
  · rw [show l=i+(l-i) by omega,FixedBitMultitape.run_add,L.1]
    exact R.2 (l-i) (by omega)

private theorem warmSquareSerial_firstHalt {Q : Type} {N : Nat} (M : FixedBitMultitape Q N)
    {n : Nat} {s z : FixedBitMultitape.Config Q N}
    (L : WarmSquareSerialLive M n s z) (Stop : M.step z=none) :
    M.runToHalt n s=some (n,z) := by
  obtain ⟨j,J,H⟩ := M.runToHalt_of_run s n (L.1.symm ▸ Stop)
  have E := M.runToHalt_spec s n j (M.run n s) H
  have K : j=n := by
    by_contra D
    exact L.2 j (Nat.lt_of_le_of_ne J D) (E.1.symm ▸ E.2.1)
  rwa [K,L.1] at H

/-- Delegate the first actual serializer row directly from resetReady,
    with no stationary charge. The remaining rows use the original
    right branch even when the requested cut is before retirement. -/
private theorem warmSquareSerial_resetReadyLive₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (i : Nat) (q : WarmSerialPhase₃) (b z : Fin (tapes₃ k+1) → Tape Bool) (Pos : 0 < i)
    (Serial : WarmSquareSerialLive (warmSerialMachine₃ k none) i
      (warmSerialStart₃,b) (q,z)) :
    WarmSquareSerialLive (warmSquareSerialMachine₃ hk Hk) i (.inl (.inr .resetReady),b)
      (.inr q,z) := by
  let M := warmSquareSerialMachine₃ hk Hk
  let S := warmSerialMachine₃ k none
  let p : FixedBitMultitape.Config WarmSerialPhase₃ (tapes₃ k+1) := (warmSerialStart₃,b)
  let r : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1) :=
    (.inl (.inr .resetReady),b)
  let endS : FixedBitMultitape.Config WarmSerialPhase₃ (tapes₃ k+1) := (q,z)
  have Gate {u} (E : S.step p=some u) :
      M.step r=some (Sum.inr u.1,u.2) := by
    apply warmSquareSerial_sameRow (A:=S) (q:=warmSerialStart₃) (out:=u) ?_ E
    intro t row H R
    change (warmSquareSerialMachine₃ hk Hk).transition (.inl (.inr .resetReady))
      (fun j => (b j).head) = some (Sum.inr u.1,row)
    rw [warmSquareSerial_readyRow₃]
    change (S.transition warmSerialStart₃ (fun j => (b j).head)).map
      (fun (tag,act) => (Sum.inr tag,act))=some (Sum.inr u.1,row)
    simp only [H,R,Option.map_some]
  change WarmSquareSerialLive S i p endS at Serial
  cases i with
  | zero => exact (Nat.not_lt_zero _ Pos).elim
  | succ i =>
    cases E : S.step p with
    | none => exact (Serial.2 0 (Nat.zero_lt_succ i) E).elim
    | some u =>
      have Rest : WarmSquareSerialLive S i u endS := by
        refine ⟨?_,?_⟩
        · simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some] using Serial.1
        · intro j J
          simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some] using
            Serial.2 (j+1) (Nat.succ_lt_succ J)
      have Q := warmSquareSerial_lift S M Sum.inr (fun V => warmSquareSerial_rightStep₃ hk Hk V) i u Rest.2
      rw [Rest.1] at Q
      have H := Gate E
      have Z : WarmSquareSerialLive M (i+1) r (.inr q,z) := by
        refine ⟨?_,?_⟩
        · simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,H,Option.getD_some] using Q.1
        · intro j J
          cases j with
          | zero =>
            change M.step r≠none
            rw [H]
            exact Option.some_ne_none _
          | succ j =>
            simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,H,Option.getD_some] using
              Q.2 j (Nat.lt_of_succ_lt_succ J)
      exact Z

/-- Literal same-machine reset-ready cut and first marker-ready halt.
    Supply the existing paid serializer/retirement segment on the exact reset bank.
    No extra row lies between the two intervals, and markerReady is a halt here. -/
private theorem mountedWarmSquareSerial_ofReset₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : Fin (tapes k) → Tape Bool) (T i : Nat)
    (b z : Fin (tapes₃ k+1) → Tape Bool)
    (Reset : (warmResetMachine₃ hk Hk).runToHalt (T+(3*T+4)) (warmResetStart₃ hk s) =
      some (T+(3*T+4),(.inr .resetReady,b)))
    (Serial : WarmSquareSerialLive (warmSerialMachine₃ k none) i
      (warmSerialStart₃,b) (.markerReady,z)) :
    let M := warmSquareSerialMachine₃ hk Hk
    let start : FixedBitMultitape.Config _ (tapes₃ k+1) :=
      (.inl (warmResetStart₃ hk s).1,(warmResetStart₃ hk s).2)
    M.run (T+(3*T+4)) start = (.inl (.inr .resetReady),b) ∧
    M.runToHalt ((T+(3*T+4))+i) start =
      some ((T+(3*T+4))+i,(.inr .markerReady,z)) := by
  intro M start
  let A := warmResetMachine₃ hk Hk
  let S := warmSerialMachine₃ k none
  let r : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1) :=
    (.inl (.inr .resetReady),b)
  have Left {u v} (E : A.step u=some v) :
      M.step (Sum.inl u.1,u.2)=some (Sum.inl v.1,v.2) := by
    rcases u with ⟨q,b₀⟩
    apply warmSquareSerial_sameRow (A:=A) (q:=q) (out:=v) ?_ E
    intro t row H R
    change (match A.transition q (fun j => (b₀ j).head) with
      | some (tag,act) => some (Sum.inl tag,act)
      | none =>
        match q with
        | .inr .resetReady => (S.transition warmSerialStart₃ (fun j => (b₀ j).head)).map
            (fun (tag,act) => (Sum.inr tag,act))
        | _ => none) = some (Sum.inl v.1,row)
    rw [H,R]
  obtain ⟨Old,_,Alive⟩ := A.runToHalt_spec (warmResetStart₃ hk s) _ _
    (.inr .resetReady,b) Reset
  have P := warmSquareSerial_lift A M Sum.inl (fun E => Left E)
    (T+(3*T+4)) (warmResetStart₃ hk s) Alive
  rw [Old] at P
  change WarmSquareSerialLive M (T+(3*T+4)) start r at P
  refine ⟨P.1,?_⟩
  have Pos : 0 < i := by
    cases i with
    | zero =>
      have H := congrArg Prod.fst Serial.1
      change warmSerialStart₃=WarmSerialPhase₃.markerReady at H
      unfold warmSerialStart₃ at H
      cases H
    | succ i => exact Nat.zero_lt_succ i
  have Z := warmSquareSerial_resetReadyLive₃ hk Hk i .markerReady b z Pos Serial
  exact warmSquareSerial_firstHalt M (warmSquareSerial_join M P Z) rfl

/- Actual specialization at the reset consumer:
   Use the same timed keeper witness for Reset via mountedWarmReset_ofSpentC0₃.
   Obtain the nine heads on b as in warmSerialFixedFWords₃ with rhs=none.
   Compose mountedWarmSerial₃ and mountedWarmSerialRetire₃ on the exact
   intermediate serialized bank. Convert their private live aliases by
   definitional equality and use warmSquareSerial_join.
   Then i is warmSerialClock₃ payload + (packet.length+1), not that sum plus
   a hold. The literal z is the original .markerReady bank, with the original
   wire/retirement/frame certificates from the two serializer theorems.
   No next-C0 admission is part of this source. -/

open Polynomial PrimeFieldFactorization.PublicFactorInputCodec PrimeFieldFactorization.PublicFactorOutputCodec

/-- Physical addresses of the original engine zero on the
    meter-extended bank. No address is acquired at the restart. -/
private def warmSquareEngineZeroAddr₃ (k : Nat) (i : Fin (engineSpan k)) :
    Fin (tapes₃ k+1) :=
  (oldAddress (oldAddress (engineAddress k 0 i))).castSucc

private def warmSquareLoaderView₃ {k : Nat} (hk : 0<k) (out : Fin (tapes₃ k+1) → Tape Bool) :
    FixedBitMultitape.Config (SourceQ k hk) (engineSpan k) :=
  (.inl (.inl (0,.tag)),fun i => out (warmSquareEngineZeroAddr₃ k i))

private theorem warmSquareLoaderView_initial₃ {k : Nat} (hk : 0<k)
    (out : Fin (tapes₃ k+1) → Tape Bool) (pay : Fin 9 → List Bool)
    (Wire : out (warmSerialC0Input₃ k)=Tape.mk₁ (bootWire (List.ofFn pay)))
    (Virgin : ∀ i : Fin (engineSpan k), i≠1 → out (warmSquareEngineZeroAddr₃ k i)=Tape.mk₁ []) :
    warmSquareLoaderView₃ hk out=residentDenseLoadInitialAt k hk pay := by
  refine Prod.ext rfl (funext fun i => ?_)
  change out (warmSquareEngineZeroAddr₃ k i)=(residentDenseLoadInitialAt k hk pay).2 i
  by_cases I : i=1
  · subst i
    exact Wire
  · rw [Virgin i I]
    symm
    revert I
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
    · intro _
      rfl
    · intro H
      exact (H rfl).elim
    · intro _
      rfl

private def warmSquarePriorAddr₃ (k : Nat) (j : Fin (tapeCount k)) : Fin (tapes₃ k+1) :=
  (oldAddress (oldAddress j)).castSucc

private def warmSquarePriorBoard₃ (k : Nat) (b : Fin (tapes₃ k+1) → Tape Bool) :
    Fin (tapeCount k) → Tape Bool := fun j => b (warmSquarePriorAddr₃ k j)

/-- Neither expanded tail is selected by engine 0 or by the first relay. -/
private structure WarmSquareTailFrame₃ (k : Nat)
    (s z : Fin (tapes₃ k+1) → Tape Bool) : Prop where
  second : ∀ i : Fin 6, z (oldAddress (tailAddress k i)).castSucc =
    s (oldAddress (tailAddress k i)).castSucc
  returns : ∀ i : Fin (tapes₃ k), tapes k ≤ i.val → z i.castSucc = s i.castSucc

private theorem WarmSquareTailFrame₃.trans {k : Nat}
    {s t z : Fin (tapes₃ k+1) → Tape Bool}
    (A : WarmSquareTailFrame₃ k s t) (B : WarmSquareTailFrame₃ k t z) :
    WarmSquareTailFrame₃ k s z :=
  ⟨fun i => (B.second i).trans (A.second i), fun i I => (B.returns i I).trans (A.returns i I)⟩

private structure WarmSquareC0Frame₃ (k : Nat)
    (s z : Fin (tapes₃ k+1) → Tape Bool) : Prop where
  prior : ∀ j : Fin (tapeCount k), engineSpan k≤j.val →
    warmSquarePriorBoard₃ k z j=warmSquarePriorBoard₃ k s j
  tail : WarmSquareTailFrame₃ k s z

/-- Literal retained F and long count, paid-reset Q and packed-return
    tapes, and the raw carry tape after its last paid read. -/
private structure WarmSquareFKeep₃ (k e : Nat) (Fword : List Bool)
    (b : Fin (tapes₃ k+1) → Tape Bool) : Prop where
  divisor : ∀ v, b (oldAddress (divisorAddress k v)).castSucc=prepackedWordTape [] Fword v
  count : ∀ v, b (oldAddress (c2CountAddress k v)).castSucc=
    prepackedWordTape [] (List.replicate (2*e+1) true) v
  quotient : ∀ v, b (oldAddress (quotientAddress k v)).castSucc=Tape.mk₁ []
  returns : ∀ (i : Fin 7), i=4 ∨ i=5 ∨ i=6 → ∀ v, b (address₃ k i v).castSucc=Tape.mk₁ []

private theorem WarmSquareFKeep₃.through {k e : Nat} {Fword : List Bool}
    {s z : Fin (tapes₃ k+1) → Tape Bool} (O : WarmSquareFKeep₃ k e Fword s)
    (W : WarmSquareTailFrame₃ k s z) : WarmSquareFKeep₃ k e Fword z := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    exact (W.second (if v then 1 else 0)).trans (O.divisor v)
  · intro v
    exact (W.second (if v then 3 else 2)).trans (O.count v)
  · intro v
    exact (W.second (if v then 5 else 4)).trans (O.quotient v)
  · intro i I v
    have H : tapes k ≤ (address₃ k i v).val := by
      rcases I with rfl|rfl|rfl <;> cases v <;> exact Nat.le_add_right _ _
    exact (W.returns _ H).trans (O.returns i I v)

private theorem warmSquareC0Away₃ {k : Nat} (j : Fin (tapeCount k)) (J : engineSpan k≤j.val) :
    ∀ i, engineAddress k 0 i≠j := by
  intro i E
  have H := congrArg Fin.val E
  have I := i.isLt
  change 0*engineSpan k+i.val=j.val at H
  omega

private theorem warmSquarePeerRange₃ {k : Nat} (r : Fin 3) (N : r≠0) (i : Fin (engineSpan k)) :
    engineSpan k≤(engineAddress k r i).val ∧ (engineAddress k r i).val<3*engineSpan k := by
  have H := i.isLt
  fin_cases r
  · exact (N rfl).elim
  · change engineSpan k≤1*engineSpan k+i.val ∧ 1*engineSpan k+i.val<3*engineSpan k
    omega
  · change engineSpan k≤2*engineSpan k+i.val ∧ 2*engineSpan k+i.val<3*engineSpan k
    omega

/-- Only the old heads really required by the original C0-to-C1 relay.
    The input/output of engine 0 are separate, paid observations. -/
private structure WarmSquareRelayOwners₃ (k e : Nat) (loans : Fin 8 → List Bool)
    (b : Fin (tapeCount k) → Tape Bool) : Prop where
  dividend : ∀ v, b (dividendAddress k v)=prepackedWordTape [] [] v
  tmp : ∀ v, b (temporaryAddress k v)=prepackedWordTape [] [] v
  peers : ∀ r : Fin 3, r≠0 → ∀ i : Fin (engineSpan k), b (engineAddress k r i)=Tape.mk₁ []
  high : ∀ v, b (highMarksAddress k v)=prepackedWordTape [] (List.replicate e true) v
  loanHeads : originalLoanHeads k loans b
  mark : b (wireMarksAddress k)=Tape.mk₁ []

private theorem WarmSquareRelayOwners₃.throughC0 {k e : Nat} {loans : Fin 8 → List Bool}
    {s z : Fin (tapes₃ k+1) → Tape Bool} (O : WarmSquareRelayOwners₃ k e loans (warmSquarePriorBoard₃ k s))
    (W : WarmSquareC0Frame₃ k s z) :
    WarmSquareRelayOwners₃ k e loans (warmSquarePriorBoard₃ k z) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro v
    have H : engineSpan k≤(dividendAddress k v).val := by
      cases v
      · change engineSpan k≤3*engineSpan k+16
        omega
      · change engineSpan k≤3*engineSpan k+17
        omega
    exact (W.prior _ H).trans (O.dividend v)
  · intro v
    have H : engineSpan k≤(temporaryAddress k v).val := by
      cases v
      · change engineSpan k≤3*engineSpan k+18
        omega
      · change engineSpan k≤3*engineSpan k+19
        omega
    exact (W.prior _ H).trans (O.tmp v)
  · intro r N i
    exact (W.prior _ (warmSquarePeerRange₃ r N i).1).trans (O.peers r N i)
  · intro v
    have H : engineSpan k≤(highMarksAddress k v).val := by
      cases v
      · change engineSpan k≤3*engineSpan k+20
        omega
      · change engineSpan k≤3*engineSpan k+21
        omega
    exact (W.prior _ H).trans (O.high v)
  · intro i v
    cases v
    · change warmSquarePriorBoard₃ k z (loanAtIndex k i false)=_
      exact (W.prior _ (by change engineSpan k≤3*engineSpan k+(2*i.val+0); omega)).trans (O.loanHeads i false)
    · change warmSquarePriorBoard₃ k z (loanAtIndex k i true)=_
      exact (W.prior _ (by change engineSpan k≤3*engineSpan k+(2*i.val+1); omega)).trans (O.loanHeads i true)
  · exact (W.prior _ (by change engineSpan k≤3*engineSpan k+22; omega)).trans O.mark


/-- Common markerReady result. Only the proof-side final projection differs. -/
private abbrev WarmSquareSerialFixedFSpec₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (e a : Nat) (x y F B : Polynomial (ZMod p)) (s : Fin (tapes k) → Tape Bool)
    (Tail : (Fin (tapes₃ k+1) → Tape Bool) → (Fin 8 → List Bool) → Prop → Prop) : Prop :=
    let m := rawWidth p
    let w := m+a
    let n := 2*e+1
    let h := 2*e-1
    let seed := canonicalBits w (2^w/p)
    let div := canonicalBits (m+1) p
    let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
    let pay₀ := denseFieldPayload (pad x e) (pad y e) seed div (List.replicate w false)
      (List.replicate n true) (List.replicate m false)
      (List.replicate m false) (List.replicate a false)
    let l₁ : Fin 8 → List Bool :=
      ![pad B (e-1),seed,div,List.replicate w false,List.replicate h true,
        List.replicate m false,List.replicate m false,List.replicate a false]
    let b₀ := fun i : Fin (tapeCount k) => s (oldAddress i)
    b₀ (engineAddress k 0 1)=Tape.mk₁ (bootWire (List.ofFn pay₀)) →
    (∀ i : Fin (engineSpan k), i≠1 → b₀ (engineAddress k 0 i)=Tape.mk₁ []) →
    (∀ (r : Fin 3), r≠0 → ∀ i : Fin (engineSpan k),
      b₀ (engineAddress k r i)=Tape.mk₁ []) →
    originalLoanHeads k l₁ b₀ →
    (∀ v, b₀ (dividendAddress k v)=prepackedWordTape [] [] v) →
    (∀ v, b₀ (temporaryAddress k v)=prepackedWordTape [] [] v) →
    b₀ (wireMarksAddress k)=Tape.mk₁ [] →
    (∀ v, b₀ (highMarksAddress k v)=prepackedWordTape [] (List.replicate e true) v) →
    (∀ v, s (divisorAddress k v)=prepackedWordTape [] (pad F (e+1)) v) →
    (∀ v, s (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v) →
    (∀ v, s (quotientAddress k v)=prepackedWordTape [] [] v) →
    let R := (x*y) %ₘ F
    let pay := warmSerialFixedFPayload₃ (k:=k) e a R none
    let packet := bootWire (List.ofFn pay)
    let SClock := warmSerialClock₃ pay+(packet.length+1)
    let M := warmSquareSerialMachine₃ hk Hk
    let start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1) :=
      (.inl (warmResetStart₃ hk s).1,(warmResetStart₃ hk s).2)
    ∃ (T : Nat) (ready out : Fin (tapes₃ k+1) → Tape Bool),
      T≤(3*residentDenseSourceCoefficientAt k+191)*
        (toomPointCount k)^(Nat.clog k (2*(n*w)+1)) ∧
      M.run (T+(3*T+4)) start=(.inl (.inr .resetReady),ready) ∧
      M.runToHalt ((T+(3*T+4))+SClock) start=
        some ((T+(3*T+4))+SClock,(.inr .markerReady,out)) ∧
      out (warmSerialC0Input₃ k)=Tape.mk₁ packet ∧
      out (warmSerialMark₃ k)=Tape.mk₁ [] ∧
      (∀ v, out (warmSerialOperand₃ k v)=Tape.mk₁ []) ∧
      ready (Fin.last (tapes₃ k))=Tape.mk₁ [] ∧
      (∀ j, j≠warmSerialC0Input₃ k → j≠warmSerialMark₃ k →
        (∀ v, j≠warmSerialOperand₃ k v) → out j=ready j) ∧
      (∀ i : Fin (engineSpan k), i≠1 → out (warmSquareEngineZeroAddr₃ k i)=Tape.mk₁ []) ∧
      Tail out l₁ (let C := residentDenseSource k hk Hk
       let init := warmSquareLoaderView₃ hk out
       let ticks := 3*denseFieldSize pay+36
       C.run ticks init=residentDenseLoadReadyAt k hk pay ∧
         ∀ j < ticks, C.step (C.run j init)≠none)

private theorem warmSquareEngineZeroVirgin₃ (k : Nat)
    (ready out : Fin (tapes₃ k+1) → Tape Bool)
    (Blank : ∀ q : Fin (tapes₃ k), warmResetDisposable₃ k q=true →
      ready q.castSucc=Tape.mk₁ [])
    (Frame : ∀ q, q≠warmSerialC0Input₃ k → q≠warmSerialMark₃ k →
      (∀ v, q≠warmSerialOperand₃ k v) → out q=ready q)
    (i : Fin (engineSpan k)) (I : i≠1) :
    out (warmSquareEngineZeroAddr₃ k i)=Tape.mk₁ [] := by
  let j := oldAddress (oldAddress (engineAddress k 0 i))
  have D : warmResetDisposable₃ k j=true := by
    unfold warmResetDisposable₃
    apply decide_eq_true
    left
    have H := i.isLt
    change 0*engineSpan k+i.val < 3*engineSpan k
    omega
  have JW : j.castSucc≠warmSerialC0Input₃ k := by
    intro E
    have H := congrArg (fun q : Fin (tapes₃ k+1) => q.val) E
    change 0*engineSpan k+i.val=0*engineSpan k+1 at H
    apply I
    apply Fin.ext
    change i.val = 1 % engineSpan k
    rw [Nat.mod_eq_of_lt (show 1 < engineSpan k by unfold engineSpan; omega)]
    simpa only [Nat.zero_mul, Nat.zero_add] using H
  have JM : j.castSucc≠warmSerialMark₃ k := by
    intro E
    have H := congrArg (fun q : Fin (tapes₃ k+1) => q.val) E
    have B := i.isLt
    change 0*engineSpan k+i.val=3*engineSpan k+22 at H
    omega
  have JR (v : Bool) : j.castSucc≠warmSerialOperand₃ k v := by
    intro E
    have H := congrArg (fun q : Fin (tapes₃ k+1) => q.val) E
    have B := i.isLt
    cases v
    · change 0*engineSpan k+i.val=3*engineSpan k+33 at H
      omega
    · change 0*engineSpan k+i.val=3*engineSpan k+34 at H
      omega
  exact (Frame _ JW JM JR).trans (Blank j D)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The same paid reset/serializer frame restores both first and later
    marker banks. All stationary words are actual reset readbacks. -/
private theorem warmSquare_markerOwners₃ (k e : Nat) (loans : Fin 8 → List Bool)
    (Fword : List Bool) (ready out : Fin (tapes₃ k+1) → Tape Bool)
    (Blank : ∀ q : Fin (tapes₃ k), warmResetDisposable₃ k q=true →
      ready q.castSucc=Tape.mk₁ [])
    (Frame : ∀ q, q≠warmSerialC0Input₃ k → q≠warmSerialMark₃ k →
      (∀ v, q≠warmSerialOperand₃ k v) → out q=ready q)
    (OMark : out (warmSerialMark₃ k)=Tape.mk₁ [])
    (ORaw : ∀ v, out (warmSerialOperand₃ k v)=Tape.mk₁ [])
    (HighRead : ∀ v, warmSquarePriorBoard₃ k ready (highMarksAddress k v)=
      prepackedWordTape [] (List.replicate e true) v)
    (LoanRead : originalLoanHeads k loans (warmSquarePriorBoard₃ k ready))
    (DivRead : ∀ v, ready (oldAddress (divisorAddress k v)).castSucc=
      prepackedWordTape [] Fword v)
    (CountRead : ∀ v, ready (warmSerialCount₃ k v)=
      prepackedWordTape [] (List.replicate (2*e+1) true) v) :
    WarmSquareRelayOwners₃ k e loans (warmSquarePriorBoard₃ k out) ∧
    WarmSquareFKeep₃ k e Fword out ∧
    ∀ q : Fin (tapes₃ k), warmResetDisposable₃ k q=true →
      q≠oldAddress (oldAddress (engineAddress k 0 1)) → out q.castSucc=Tape.mk₁ [] := by
  have OldC0 : (warmSerialC0Input₃ k).val=1 := by
    change 0*engineSpan k+1 % engineSpan k=1
    rw [Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt (show 1<engineSpan k by unfold engineSpan; omega)]
  have Nontriv : 1<engineSpan k := by unfold engineSpan; omega
  have ParkRange (j : Fin (tapes₃ k)) (Lo : engineSpan k≤j.val)
      (NotMark : j.val≠3*engineSpan k+22) (Hi : j.val<3*engineSpan k+33) :
      out j.castSucc=ready j.castSucc := by
    apply Frame
    · intro E
      have H := congrArg Fin.val E
      change j.val=(warmSerialC0Input₃ k).val at H
      rw [OldC0] at H
      omega
    · intro E
      exact NotMark (congrArg Fin.val E)
    · intro v E
      have H := congrArg Fin.val E
      cases v
      · change j.val=3*engineSpan k+33 at H
        omega
      · change j.val=3*engineSpan k+34 at H
        omega
  have ParkLane (j : Fin (tapeCount k)) (Lo : engineSpan k≤j.val) (Hi : j.val<3*engineSpan k+22) :
      warmSquarePriorBoard₃ k out j=warmSquarePriorBoard₃ k ready j := by
    apply ParkRange (oldAddress (oldAddress j)) Lo
    · change j.val≠3*engineSpan k+22
      omega
    · change j.val<3*engineSpan k+33
      omega
  have ParkHigh (j : Fin (tapes₃ k)) (offset : Nat)
      (At : j.val=3*engineSpan k+offset) (Lo : 23≤offset) (Hi : offset<33) :
      out j.castSucc=ready j.castSucc :=
    ParkRange j (by omega) (by omega) (by omega)
  have NativeBlank (j : Fin (tapes₃ k)) (offset : Nat)
      (At : j.val=3*engineSpan k+offset) (Lo : 27≤offset) (Hi : offset<33) :
      out j.castSucc=Tape.mk₁ [] := by
    refine (ParkHigh j offset At (by omega) Hi).trans (Blank j ?_)
    unfold warmResetDisposable₃
    exact decide_eq_true (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩)))
  have BlankLane (j : Fin (tapeCount k)) (Lo : engineSpan k≤j.val)
      (D : j.val<3*engineSpan k ∨ (3*engineSpan k+16≤j.val ∧ j.val<3*engineSpan k+20)) :
      warmSquarePriorBoard₃ k out j=Tape.mk₁ [] := by
    refine (ParkLane j Lo (by rcases D with H|H <;> omega)).trans (Blank (oldAddress (oldAddress j)) ?_)
    unfold warmResetDisposable₃
    apply decide_eq_true
    rcases D with H|H
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
  have Own : WarmSquareRelayOwners₃ k e loans (warmSquarePriorBoard₃ k out) := by
    refine ⟨?_,?_,?_,?_,?_,OMark⟩
    · intro v
      cases v
      · exact BlankLane (dividendAddress k false) (by change engineSpan k≤3*engineSpan k+16; omega)
          (Or.inr ⟨le_rfl,
            by change 3*engineSpan k+16<3*engineSpan k+20; omega⟩)
      · exact BlankLane (dividendAddress k true) (by change engineSpan k≤3*engineSpan k+17; omega)
          (Or.inr ⟨by change 3*engineSpan k+16≤3*engineSpan k+17; omega,
            by change 3*engineSpan k+17<3*engineSpan k+20; omega⟩)
    · intro v
      cases v
      · exact BlankLane (temporaryAddress k false) (by change engineSpan k≤3*engineSpan k+18; omega)
          (Or.inr ⟨by change 3*engineSpan k+16≤3*engineSpan k+18; omega,
            by change 3*engineSpan k+18<3*engineSpan k+20; omega⟩)
      · exact BlankLane (temporaryAddress k true) (by change engineSpan k≤3*engineSpan k+19; omega)
          (Or.inr ⟨by change 3*engineSpan k+16≤3*engineSpan k+19; omega,
            by change 3*engineSpan k+19<3*engineSpan k+20; omega⟩)
    · intro r N i
      have H := warmSquarePeerRange₃ r N i
      exact BlankLane _ H.1 (Or.inl H.2)
    · intro v
      have H := HighRead v
      cases v
      · exact (ParkLane (highMarksAddress k false) (by change engineSpan k≤3*engineSpan k+20; omega)
          (by change 3*engineSpan k+20<3*engineSpan k+22; omega)).trans H
      · exact (ParkLane (highMarksAddress k true) (by change engineSpan k≤3*engineSpan k+21; omega)
          (by change 3*engineSpan k+21<3*engineSpan k+22; omega)).trans H
    · intro i v
      have I := i.isLt
      have H := LoanRead i v
      cases v
      · change warmSquarePriorBoard₃ k ready (loanAtIndex k i false)=_ at H
        change warmSquarePriorBoard₃ k out (loanAtIndex k i false)=_
        exact (ParkLane _ (by change engineSpan k≤3*engineSpan k+(2*i.val+0); omega)
          (by change 3*engineSpan k+(2*i.val+0)<3*engineSpan k+22; omega)).trans H
      · change warmSquarePriorBoard₃ k ready (loanAtIndex k i true)=_ at H
        change warmSquarePriorBoard₃ k out (loanAtIndex k i true)=_
        exact (ParkLane _ (by change engineSpan k≤3*engineSpan k+(2*i.val+1); omega)
          (by change 3*engineSpan k+(2*i.val+1)<3*engineSpan k+22; omega)).trans H
  have FKeep : WarmSquareFKeep₃ k e Fword out := by
    refine ⟨?_,?_,?_,?_⟩
    · intro v
      let q := oldAddress (divisorAddress k v)
      have Q := ParkHigh q (if v then 24 else 23) (by cases v <;> rfl)
        (by cases v <;> decide) (by cases v <;> decide)
      exact Q.trans (DivRead v)
    · intro v
      have Q := ParkHigh (oldAddress (c2CountAddress k v)) (if v then 26 else 25)
        (by cases v <;> rfl) (by cases v <;> decide) (by cases v <;> decide)
      exact Q.trans (CountRead v)
    · intro v
      exact NativeBlank (oldAddress (quotientAddress k v)) (if v then 28 else 27)
        (by cases v <;> rfl) (by cases v <;> decide) (by cases v <;> decide)
    · intro i I v
      rcases I with rfl|rfl|rfl
      · exact NativeBlank (address₃ k 4 v) (if v then 30 else 29)
          (by cases v <;> rfl) (by cases v <;> decide) (by cases v <;> decide)
      · exact NativeBlank (address₃ k 5 v) (if v then 32 else 31)
          (by cases v <;> rfl) (by cases v <;> decide) (by cases v <;> decide)
      · exact ORaw v
  have ResetVirgin : ∀ l : Fin (tapes₃ k), warmResetDisposable₃ k l=true →
      l≠oldAddress (oldAddress (engineAddress k 0 1)) → out l.castSucc=Tape.mk₁ [] := by
    intro l D J
    by_cases M : l.castSucc=warmSerialMark₃ k
    · rw [M]
      exact OMark
    · have JW : l.castSucc≠warmSerialC0Input₃ k := by
        intro E
        exact J (Fin.ext (congrArg (fun q : Fin (tapes₃ k+1) => q.val) E))
      have JR (v : Bool) : l.castSucc≠warmSerialOperand₃ k v := by
        intro E
        have K : l=address₃ k 6 v := Fin.ext (congrArg (fun q : Fin (tapes₃ k+1) => q.val) E)
        have Bad : false=true := by simpa only [K,warmReset_keepsCarry₃] using D
        cases Bad
      exact (Frame _ JW M JR).trans (Blank l D)
  exact ⟨Own,FKeep,ResetVirgin⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Start from the original paid fixed-F inlet. The old timed keeper,
    its physical reset and the square serializer use the same mounted
    bank. The last tag is markerReady, not admission to the next C0. -/
private theorem mountedWarmSquareSerial_fixedFWithOwners₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (x y F B : Polynomial (ZMod p))
    (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (MonicF : F.Monic) (DegreeF : F.natDegree=e+1) (DB : B.natDegree≤e-1)
    (InverseB : (X^e : (ZMod p)[X]) ∣ F.reflect (e+1)*B-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (s : Fin (tapes k) → Tape Bool) :
    WarmSquareSerialFixedFSpec₃ hk Hk e a x y F B s
      (fun b loans Load => Load ∧
        WarmSquareRelayOwners₃ k e loans (warmSquarePriorBoard₃ k b) ∧
        WarmSquareFKeep₃ k e ((residentDenseCoefficients (rawWidth p) (e+1) F).flatten) b ∧
        ∀ l : Fin (tapes₃ k), warmResetDisposable₃ k l=true →
          l≠oldAddress (oldAddress (engineAddress k 0 1)) → b l.castSucc=Tape.mk₁ []) := by
  delta WarmSquareSerialFixedFSpec₃
  intro m w n h seed div pad pay₀ l₁ b₀
    Wire0 Work0 Peers Loans StartA Tmp Mark High Ftail CountTail QTail R pay packet SClock M start
  obtain ⟨t₀,r₁,t₁,r₂,t₂,rA,rZ,i,j,old,_,_,_,_,Timed,_,Carry,HighOut,LoanOut,FOut,TailOut,Spent,PaidLoad⟩ :=
    mountedFixedFModProductCarryClockWithC0Input₃ hk Hk e a he ha x y F B
      DX DY MonicF DegreeF DB InverseB Safe s
      Wire0 Work0 Peers Loans StartA Tmp Mark High Ftail CountTail QTail
  let low := rawCoefficients ((denseCoeffs (x*y) n).take (e+1))
  let dt := (low.length+1+rA+1+rZ+1)+i+1
  let T := ((t₀+r₁+t₁+r₂+t₂)+dt)+1+j
  have Clock : t₀≤T := by
    dsimp only [T]
    omega
  have OldRun : (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).runToHalt T
      (.inl (start₃ k hk),initialBank₃ k s)=some (T,(.inr .ready,old)) := Timed.2
  have Ready :
      ∃ (ready : Fin (tapes₃ k+1) → Tape Bool),
        (warmResetMachine₃ hk Hk).runToHalt (T+(3*T+4)) (warmResetStart₃ hk s)=
          some (T+(3*T+4),(.inr .resetReady,ready)) ∧
        (∀ q : Fin (tapes₃ k), warmResetDisposable₃ k q=true → ready q.castSucc=Tape.mk₁ []) ∧
        (∀ q : Fin (tapes₃ k), warmResetDisposable₃ k q=false → ready q.castSucc=old q) ∧
        ready (Fin.last (tapes₃ k))=Tape.mk₁ [] :=
    ⟨_,mountedWarmReset_ofSpentC0₃ hk Hk s old pay₀ t₀ T OldRun Spent PaidLoad Clock
      Work0 Peers StartA Tmp Mark QTail⟩
  obtain ⟨ready,Reset,Blank,Keep,Tick⟩ := Ready
  have Raw (v : Bool) : ready (warmSerialOperand₃ k v)=
      prepackedWordTape [] (rawCoefficients (denseCoeffs R (e+1))) v :=
    (Keep _ (warmReset_keepsCarry₃ k v)).trans (Carry v)
  have KeepLoans :
      originalLoanHeads k (warmSerialOldLoans₃ p e a (pad B (e-1)))
        (fun q => ready (oldAddress (oldAddress q)).castSucc) := by
    intro q v
    cases v
    · change ready (oldAddress (oldAddress (loanAtIndex k q false))).castSucc =
        prepackedWordTape [] (l₁ q) false
      exact (Keep _ (warmReset_keepsLoans₃ k q false)).trans (LoanOut q false)
    · change ready (oldAddress (oldAddress (loanAtIndex k q true))).castSucc =
        prepackedWordTape [] (l₁ q) true
      exact (Keep _ (warmReset_keepsLoans₃ k q true)).trans (LoanOut q true)
  have Count (v : Bool) :
      ready (warmSerialCount₃ k v)=prepackedWordTape [] (List.replicate (2*e+1) true) v :=
    (Keep _ (warmReset_keepsSecondInputs₃ k v).2).trans (TailOut v)
  have Heads : WarmSerialWords₃ k none ready pay :=
    warmSerialFixedFWords₃ e a R none ready (pad B (e-1)) Raw
      (by intro _ _ H; cases H) KeepLoans Count
  have WireBlank : ready (warmSerialC0Input₃ k)=Tape.mk₁ [] := by
    apply Blank (oldAddress (oldAddress (engineAddress k 0 1)))
    unfold warmResetDisposable₃
    apply decide_eq_true
    left
    have H := (1 : Fin (engineSpan k)).isLt
    change 1 < engineSpan k at H
    change 0*engineSpan k+1 < 3*engineSpan k
    omega
  have MarkBlank : ready (warmSerialMark₃ k)=Tape.mk₁ [] := by
    apply Blank (oldAddress (oldAddress (wireMarksAddress k)))
    unfold warmResetDisposable₃
    apply decide_eq_true
    exact Or.inr (Or.inr (Or.inl rfl))
  obtain ⟨c,Serial,CWire,CMark,CHeads,SerialFrame⟩ :=
    mountedWarmSerial₃ k none ready pay Heads WireBlank MarkBlank
  have C0 (v : Bool) : c (warmSerialOperand₃ k v)=prepackedWordTape [] (pay 0) v :=
    CHeads 0 v
  have Fit : (pay 0).length≤packet.length :=
    warmSerial_fieldFits (pay 0) (List.ofFn pay) (List.mem_ofFn.mpr ⟨0,rfl⟩)
  obtain ⟨out,Retire,OWire,OMark,ORaw,_,RetireFrame⟩ :=
    mountedWarmSerialRetire₃ k (warmSerialMachine₃ k none) .serialized .markerReady
      (fun _ => rfl) (pay 0) packet c Fit CWire CMark C0
  have S₁ : WarmSquareSerialLive (warmSerialMachine₃ k none) (warmSerialClock₃ pay)
      (warmSerialStart₃,ready) (.serialized,c) := Serial
  have S₂ : WarmSquareSerialLive (warmSerialMachine₃ k none) (packet.length+1)
      (.serialized,c) (.markerReady,out) := Retire
  have Joined : WarmSquareSerialLive (warmSerialMachine₃ k none) SClock
      (warmSerialStart₃,ready) (.markerReady,out) :=
    warmSquareSerial_join (warmSerialMachine₃ k none) S₁ S₂
  have Exact := mountedWarmSquareSerial_ofReset₃ hk Hk s T SClock ready out Reset Joined
  change (∀ q, q≠warmSerialMark₃ k → (∀ v, q≠warmSerialOperand₃ k v) → out q=c q) at RetireFrame
  have Frame (q : Fin (tapes₃ k+1)) (JW : q≠warmSerialC0Input₃ k)
      (JM : q≠warmSerialMark₃ k) (JR : ∀ v, q≠warmSerialOperand₃ k v) :
      out q=ready q :=
    (RetireFrame q JM JR).trans (SerialFrame q JW JM)
  have Virgin := warmSquareEngineZeroVirgin₃ k ready out Blank Frame
  have HighRead (v : Bool) : warmSquarePriorBoard₃ k ready (highMarksAddress k v)=
      prepackedWordTape [] (List.replicate e true) v :=
    (Keep _ (warmReset_keepsHighCount₃ k v)).trans (HighOut v)
  have DivRead (v : Bool) : ready (oldAddress (divisorAddress k v)).castSucc=
      prepackedWordTape [] (pad F (e+1)) v :=
    (Keep _ (warmReset_keepsSecondInputs₃ k v).1).trans ((FOut v).trans (Ftail v))
  obtain ⟨Own,FKeep,ResetVirgin⟩ :=
    warmSquare_markerOwners₃ k e l₁ (pad F (e+1)) ready out Blank Frame OMark ORaw
      HighRead KeepLoans DivRead Count
  have Init : warmSquareLoaderView₃ hk out=residentDenseLoadInitialAt k hk pay :=
    warmSquareLoaderView_initial₃ hk out pay OWire Virgin
  have Load := mountedResidentDenseLoadOnlyAt k hk Hk pay
  refine ⟨T,ready,out,Timed.1,Exact.1,Exact.2,OWire,OMark,ORaw,Tick,Frame,Virgin,?_,Own,FKeep,ResetVirgin⟩
  change (residentDenseSource k hk Hk).run (3*denseFieldSize pay+36)
      (warmSquareLoaderView₃ hk out)=residentDenseLoadReadyAt k hk pay ∧
    ∀ j < 3*denseFieldSize pay+36, (residentDenseSource k hk Hk).step
      ((residentDenseSource k hk Hk).run j (warmSquareLoaderView₃ hk out))≠none
  rw [Init]
  exact Load

/-- The legacy markerReady interface is precisely the old projection. -/
private theorem mountedWarmSquareSerial_fixedF₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (x y F B : Polynomial (ZMod p))
    (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (MonicF : F.Monic) (DegreeF : F.natDegree=e+1) (DB : B.natDegree≤e-1)
    (InverseB : (X^e : (ZMod p)[X]) ∣ F.reflect (e+1)*B-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (s : Fin (tapes k) → Tape Bool) :
    WarmSquareSerialFixedFSpec₃ hk Hk e a x y F B s (fun _ _ Load => Load) := by
  delta WarmSquareSerialFixedFSpec₃
  intro m w n h seed div pad pay₀ l₁ b₀
    Wire0 Work0 Peers Loans StartA Tmp Mark High Ftail CountTail QTail R pay packet SClock M start
  obtain ⟨T,ready,out,Cost,Reset,Paid,Wire,MarkOut,Raw,Tick,Frame,Virgin,Load,_⟩ :=
    mountedWarmSquareSerial_fixedFWithOwners₃ hk Hk e a he ha x y F B
      DX DY MonicF DegreeF DB InverseB Safe s
      Wire0 Work0 Peers Loans StartA Tmp Mark High Ftail CountTail QTail
  exact ⟨T,ready,out,Cost,Reset,Paid,Wire,MarkOut,Raw,Tick,Frame,Virgin,Load⟩


/-- Actual native C0 tag reader on the already metered board. -/
private def warmSquareNextC0Start₃ (k : Nat) (hk : 0<k) : WarmResetPhase₃ k hk :=
  .inl (.inl (start₃ k hk))

private def warmSquareNextC0AfterTag₃ (k : Nat) (hk : 0<k) (bit : Bool) :
    WarmResetPhase₃ k hk :=
  let p : PrepackedLoadPhase := if bit then .digit else .back .rewindStart
  let q : Phase k hk := .inl (.inl (.inl (0,p)))
  .inl (.inl (.inl (.inl q)))

/-- The only new dispatch is at markerReady, and it performs the first
    native C0 loader row, including its original meter action. -/
private def warmSquareNextC0Machine₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :
    FixedBitMultitape (WarmSquareSerialTag₃ k hk) (tapes₃ k+1) :=
  let M := warmSquareSerialMachine₃ hk Hk
  { M with transition := fun q h =>
    match q with
    | .inr .markerReady =>
      ((warmResetMachine₃ hk Hk).transition (warmSquareNextC0Start₃ k hk) h).map
        (fun (t,row) => (.inl t,row))
    | _ => M.transition q h }

private theorem warmSquareNextC0_gate₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (b : Fin (tapes₃ k+1) → Tape Bool) :
    (warmSquareNextC0Machine₃ hk Hk).step (.inr .markerReady,b) =
      ((warmResetMachine₃ hk Hk).step (warmSquareNextC0Start₃ k hk,b)).map
        (fun (q,t) => (.inl q,t)) := by
  simp only [FixedBitMultitape.step,warmSquareNextC0Machine₃,Option.map_map]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem warmSquareNextC0_tag₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (h : Fin (tapes₃ k+1) → Bool) :
    ((warmResetMachine₃ hk Hk).transition (warmSquareNextC0Start₃ k hk) h).map Prod.fst =
      some (warmSquareNextC0AfterTag₃ k hk (h (warmSerialC0Input₃ k))) := rfl

private theorem warmSquareNextC0_meterRow₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (h : Fin (tapes₃ k+1) → Bool) (q : WarmResetPhase₃ k hk) (row : Row (tapes₃ k+1))
    (E : (warmResetMachine₃ hk Hk).transition (warmSquareNextC0Start₃ k hk) h=some (q,row)) :
    row (Fin.last (tapes₃ k))=(true,some Dir.right) := by
  let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
  let heads : Fin (tapes₃ k) → Bool := fun i => h i.castSucc
  change (match A.transition (.inl (start₃ k hk)) heads with
    | some (s,r) => some (Sum.inl s,Fin.lastCases (true,some Dir.right) r)
    | none => none) = some (q,row) at E
  cases V : A.transition (.inl (start₃ k hk)) heads with
  | none => rw [V] at E; cases E
  | some u =>
    rcases u with ⟨s,r⟩
    rw [V] at E
    have H : Fin.lastCases (true,some Dir.right) r=row :=
      congrArg Prod.snd (Option.some.inj E)
    rw [← H]
    simp only [Fin.lastCases_last]

private theorem warmSquareNextC0_livePrefixStep₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    {s t : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1)}
    (E : (warmSquareSerialMachine₃ hk Hk).step s=some t) :
    (warmSquareNextC0Machine₃ hk Hk).step s=some t := by
  rcases s with ⟨p,b⟩
  cases p with
  | inl p => exact E
  | inr p =>
    cases p with
    | «prefix» p => exact E
    | rest p => exact E
    | serialized => exact E
    | markerReady =>
      change none=some t at E
      cases E

/-- The actual next loader row, from a live (not necessarily first) markerReady cut. -/
private theorem mountedWarmSquare_liveC0Row₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1))
    (n : Nat) (out : Fin (tapes₃ k+1) → Tape Bool)
    (Prefix : WarmSquareSerialLive (warmSquareNextC0Machine₃ hk Hk) n start (.inr .markerReady,out))
    (Fresh : out (Fin.last (tapes₃ k))=Tape.mk₁ []) :
    let M := warmSquareNextC0Machine₃ hk Hk
    let st := warmSquareNextC0AfterTag₃ k hk (out (warmSerialC0Input₃ k)).head
    ∃ b : Fin (tapes₃ k+1) → Tape Bool,
      (warmResetMachine₃ hk Hk).step (warmSquareNextC0Start₃ k hk,out)=some (st,b) ∧
      M.step (.inr .markerReady,out)=some (.inl st,b) ∧
      WarmSquareSerialLive M (n+1) start (.inl st,b) ∧
      b (Fin.last (tapes₃ k))=Tape.mk₂ [true] [] := by
  intro M st
  let m := Fin.last (tapes₃ k)
  let A := warmResetMachine₃ hk Hk
  let h := fun j => (out j).head
  let q₀ := warmSquareNextC0Start₃ k hk
  have Tag := warmSquareNextC0_tag₃ hk Hk h
  change ((A.transition q₀ h).map Prod.fst)=some st at Tag
  cases E : A.transition q₀ h with
  | none => rw [E] at Tag; cases Tag
  | some u =>
    rcases u with ⟨q,row⟩
    have Q : q=st := by simpa only [E,Option.map_some,Option.some.injEq] using Tag
    let b := fun i =>
      let w := (out i).write (row i).1
      match (row i).2 with
      | none => w
      | some d => w.move d
    have Native : A.step (q₀,out)=some (st,b) := by
      change ((A.transition q₀ h).map _) = _
      rw [E,Q]
      rfl
    have New : M.step (.inr .markerReady,out)=some (.inl st,b) := by
      rw [show M=warmSquareNextC0Machine₃ hk Hk from rfl,warmSquareNextC0_gate₃,Native]
      rfl
    have Mark : b m = Tape.mk₂ [true] [] := by
      have Action : row m=(true,some Dir.right) := warmSquareNextC0_meterRow₃ hk Hk h q row E
      change (match (row m).2 with
        | none => (out m).write (row m).1
        | some d => ((out m).write (row m).1).move d) = _
      rw [Action,Fresh]
      have Append (p : List Bool) :
          ((Tape.mk₂ p []).write true).move .right=Tape.mk₂ (true::p) [] := by
        simp only [Tape.mk₂,Tape.mk',Tape.write,Tape.move,ListBlank.cons_mk]
        rfl
      exact Append []
    have One : WarmSquareSerialLive M 1 (.inr .markerReady,out) (.inl st,b) := by
      refine ⟨by simp only [FixedBitMultitape.run,FixedBitMultitape.advance,New,Option.getD_some],?_⟩
      intro i I
      have K : i=0 := by omega
      subst i
      change M.step (.inr .markerReady,out)≠none
      rw [New]
      exact Option.some_ne_none _
    exact ⟨b,Native,New,warmSquareSerial_join M Prefix One,Mark⟩

/-- Consume the literal markerReady halt produced by the paid square
    serializer. The same packet/cursor remains at the cut, and the next
    clock tick is the first actual native C0 row, not a phase-only hold.
    No subsequent loader row is asserted. -/
private theorem mountedWarmSquare_nextC0Row₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1))
    (n : Nat) (ready out : Fin (tapes₃ k+1) → Tape Bool) (packet : List Bool)
    (Paid : (warmSquareSerialMachine₃ hk Hk).runToHalt n start=some (n,(.inr .markerReady,out)))
    (Wire : out (warmSerialC0Input₃ k)=Tape.mk₁ packet)
    (Tick : ready (Fin.last (tapes₃ k))=Tape.mk₁ [])
    (Park : ∀ i, i≠warmSerialC0Input₃ k → i≠warmSerialMark₃ k →
      (∀ v, i≠warmSerialOperand₃ k v) → out i=ready i) :
    let M := warmSquareNextC0Machine₃ hk Hk
    let hbit := (out (warmSerialC0Input₃ k)).head
    let st := warmSquareNextC0AfterTag₃ k hk hbit
    ∃ b : Fin (tapes₃ k+1) → Tape Bool,
      (warmResetMachine₃ hk Hk).step (warmSquareNextC0Start₃ k hk,out)=some (st,b) ∧
      M.step (.inr .markerReady,out)=some (.inl st,b) ∧
      M.run n start=(.inr .markerReady,out) ∧
      (M.run n start).2 (warmSerialC0Input₃ k)=Tape.mk₁ packet ∧
      WarmSquareSerialLive M (n+1) start (.inl st,b) ∧
      out (Fin.last (tapes₃ k))=Tape.mk₁ [] ∧
      b (Fin.last (tapes₃ k))=Tape.mk₂ [true] [] := by
  intro M hbit st
  let m := Fin.last (tapes₃ k)
  have Apart (j : Fin (tapes₃ k)) : m≠j.castSucc := by
    intro E
    have H := congrArg Fin.val E
    change tapes₃ k=j.val at H
    exact (Nat.ne_of_lt j.isLt) H.symm
  have Fresh : out m=Tape.mk₁ [] :=
    (Park m (Apart _) (Apart _) (fun v => Apart (address₃ k 6 v))).trans Tick

  let O := warmSquareSerialMachine₃ hk Hk
  obtain ⟨End,_,Live⟩ := O.runToHalt_spec start n n (.inr .markerReady,out) Paid
  have P := warmSquareSerial_lift O M id (fun H => warmSquareNextC0_livePrefixStep₃ hk Hk H)
    n start Live
  rw [End] at P
  change WarmSquareSerialLive M n start (.inr .markerReady,out) at P
  obtain ⟨b,Native,New,Joined,Mark⟩ :=
    mountedWarmSquare_liveC0Row₃ hk Hk start n out P Fresh
  have Read : (M.run n start).2 (warmSerialC0Input₃ k)=Tape.mk₁ packet := by
    rw [P.1]
    exact Wire
  exact ⟨b,Native,New,P.1,Read,Joined,Fresh,Mark⟩


/- Apply to the same witnesses returned by mountedWarmSquareSerial_fixedF₃:
   Paid = the markerReady first halt, Wire = its packet equality,
   Tick/Park = its existing meter and off-three frame. The old measured
   prefix stays n; the only additional live step is native C0 tag read.
   No full reload, next arithmetic product or DDF dispatch is asserted. -/

private theorem warmSquareNextC0_nativeStep₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    {s t : FixedBitMultitape.Config (WarmResetPhase₃ k hk) (tapes₃ k+1)}
    (E : (warmResetMachine₃ hk Hk).step s=some t) :
    (warmSquareNextC0Machine₃ hk Hk).step (.inl s.1,s.2)=some (.inl t.1,t.2) := by
  rcases s with ⟨q,b⟩
  apply warmSquareSerial_sameRow (A:=warmResetMachine₃ hk Hk) (q:=q) (out:=t) ?_ E
  intro r row H Q
  simp only [warmSquareNextC0Machine₃,warmSquareSerialMachine₃,H,Q]

/-- The measured first native C0 row at a live marker, independent of how
    that marker was reached. The outer prefix includes this row once. -/
private abbrev WarmSquareC0Admitted₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1))
    (n : Nat) (out : Fin (tapes₃ k+1) → Tape Bool) : Prop :=
  let M := warmSquareNextC0Machine₃ hk Hk
  M.run n start=(.inr .markerReady,out) ∧
  out (Fin.last (tapes₃ k))=Tape.mk₁ [] ∧
  ∃ first : FixedBitMultitape.Config (WarmResetPhase₃ k hk) (tapes₃ k+1),
    (warmResetMachine₃ hk Hk).step (warmSquareNextC0Start₃ k hk,out)=some first ∧
    WarmSquareSerialLive M (n+1) start (.inl first.1,first.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Reuse the same metered phase splice for any positive live engine-0
    prefix. Reuse its first admitted C0 row at markerReady and transport
    only the remaining L−1 rows. -/
private theorem mountedWarmSquare_nextC0Prefix₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1))
    (n : Nat) (out : Fin (tapes₃ k+1) → Tape Bool)
    (L : Nat) (loaded : FixedBitMultitape.Config (SourceQ k hk) (engineSpan k)) (Lpos : 0 < L)
    (Admitted : WarmSquareC0Admitted₃ hk Hk start n out)
    (Load : let C := residentDenseSource k hk Hk
            let init := warmSquareLoaderView₃ hk out
            C.run L init=loaded ∧
              ∀ j < L, C.step (C.run j init)≠none) :
    let M := warmSquareNextC0Machine₃ hk Hk
    let tag : SourceQ k hk → WarmResetPhase₃ k hk :=
      fun q => .inl (.inl (.inl (.inl (.inl q))))
    ∃ (first : FixedBitMultitape.Config (WarmResetPhase₃ k hk) (tapes₃ k+1))
      (last : Fin (tapes₃ k+1) → Tape Bool),
      M.run n start=(.inr .markerReady,out) ∧
      M.step (.inr .markerReady,out)=some (.inl first.1,first.2) ∧
      M.run (n+1) start=(.inl first.1,first.2) ∧
      WarmSquareSerialLive M (n+L) start (.inl (tag loaded.1),last) ∧
      last (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate L true) [] ∧
      (∀ i, last (warmSquareEngineZeroAddr₃ k i)=loaded.2 i) ∧
      WarmSquareC0Frame₃ k out last := by
  intro M tag
  obtain ⟨At,Fresh,first,Native,FirstLive⟩ := Admitted
  have Gate : M.step (.inr .markerReady,out)=some (.inl first.1,first.2) := by
    rcases first with ⟨q,b⟩
    simpa only [Native,Option.map_some] using warmSquareNextC0_gate₃ hk Hk out
  let q₀ := warmSquareNextC0Start₃ k hk
  let N := warmResetMachine₃ hk Hk
  let core : Fin (tapes₃ k) → Tape Bool := fun i => out i.castSucc
  have Same : warmResetBank core (Tape.mk₁ [])=out := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [warmResetBank,Fin.lastCases_last] using Fresh.symm
    · simp only [warmResetBank,Fin.lastCases_castSucc,core]
  let p := (warmSquareLoaderView₃ hk out).1
  let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
  let src : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (.inl (.inl (.inl (.inl p))),core)
  obtain ⟨dest,Run,Live,Read,Frame,Tail₂,Tail₃⟩ :=
    warmEntryC0_livePrefixWithFrame₃ hk Hk core p L loaded Load.1 Load.2
  have Meter := mountedWarmEntry_meterLivePrefix₃ hk Hk src L Live
  let last := warmResetBank dest (Tape.mk₂ (List.replicate L true) [])
  let fin : FixedBitMultitape.Config (WarmResetPhase₃ k hk) (tapes₃ k+1) :=
    (tag loaded.1,last)
  have Whole : WarmSquareSerialLive N L (q₀,out) fin := by
    change A.run L src=(.inl (.inl (.inl (.inl loaded.1))),dest) at Run
    change N.run L (q₀,warmResetBank core (Tape.mk₁ [])) =
        (.inl (A.run L src).1,warmResetBank (A.run L src).2 (Tape.mk₂ (List.replicate L true) [])) ∧
      ∀ j < L, N.step (N.run j (q₀,warmResetBank core (Tape.mk₁ [])))≠none at Meter
    rw [Run,Same] at Meter
    exact Meter
  have Hit : N.step (q₀,out)=some first := Native
  have Cut (j : Nat) : N.run (j+1) (q₀,out)=N.run j first := by
    simp only [FixedBitMultitape.run,FixedBitMultitape.advance,Hit,Option.getD_some]
  have Tail : WarmSquareSerialLive N (L-1) first fin := by
    constructor
    · rw [← Cut,show (L-1)+1=L by omega]
      exact Whole.1
    · intro j J
      rw [← Cut]
      exact Whole.2 (j+1) (by omega)
  have Continued := warmSquareSerial_lift N M Sum.inl
    (fun E => warmSquareNextC0_nativeStep₃ hk Hk E) (L-1) first Tail.2
  rw [Tail.1] at Continued
  change WarmSquareSerialLive M (L-1) (.inl first.1,first.2) (.inl fin.1,fin.2) at Continued
  have P : WarmSquareSerialLive M (n+1) start (.inl first.1,first.2) := FirstLive
  have Both := warmSquareSerial_join M P Continued
  rw [show (n+1)+(L-1)=n+L by omega] at Both
  refine ⟨first,last,At,Gate,P.1,Both,?_,?_,?_⟩
  · simp only [last,warmResetBank,Fin.lastCases_last]
  · intro i
    change last (oldAddress (oldAddress (engineAddress k 0 i))).castSucc=loaded.2 i
    simp only [last,warmResetBank,Fin.lastCases_castSucc]
    exact Read i
  · refine ⟨?_,⟨?_,?_⟩⟩
    · intro j J
      change last (oldAddress (oldAddress j)).castSucc=out (oldAddress (oldAddress j)).castSucc
      simp only [last,warmResetBank,Fin.lastCases_castSucc]
      exact Frame j (warmSquareC0Away₃ j J)
    · intro j
      simp only [last,warmResetBank,Fin.lastCases_castSucc]
      exact Tail₂ j
    · intro j J
      simp only [last,warmResetBank,Fin.lastCases_castSucc]
      exact Tail₃ j J


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The actual next-loader interval on the original meter-extended bank.
    The existing first row consumes the transition from markerReady.
    The remaining native interval has L−1 rows, not a second load of L. -/
private theorem mountedWarmSquare_nextC0Load₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1))
    (n : Nat) (out : Fin (tapes₃ k+1) → Tape Bool) (pay : Fin 9 → List Bool)
    (Admitted : WarmSquareC0Admitted₃ hk Hk start n out)
    (Load : let C := residentDenseSource k hk Hk
            let init := warmSquareLoaderView₃ hk out
            let L := 3*denseFieldSize pay+36
            C.run L init=residentDenseLoadReadyAt k hk pay ∧
              ∀ j < L, C.step (C.run j init)≠none) :
    let M := warmSquareNextC0Machine₃ hk Hk
    let L := 3*denseFieldSize pay+36
    let loaded := residentDenseLoadReadyAt k hk pay
    let tag : SourceQ k hk → WarmResetPhase₃ k hk :=
      fun q => .inl (.inl (.inl (.inl (.inl q))))
    ∃ (first : FixedBitMultitape.Config (WarmResetPhase₃ k hk) (tapes₃ k+1))
      (last : Fin (tapes₃ k+1) → Tape Bool),
      M.run n start=(.inr .markerReady,out) ∧
      M.step (.inr .markerReady,out)=some (.inl first.1,first.2) ∧
      M.run (n+1) start=(.inl first.1,first.2) ∧
      WarmSquareSerialLive M (n+L) start (.inl (tag loaded.1),last) ∧
      last (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate L true) [] ∧
      ∀ i, last (warmSquareEngineZeroAddr₃ k i)=loaded.2 i := by
  intro M L loaded tag
  have H : 0 < L := by
    dsimp only [L]
    omega
  obtain ⟨first,last,At,Gate,Once,Live,Meter,Read,_⟩ :=
    mountedWarmSquare_nextC0Prefix₃ hk Hk start n out L loaded H Admitted Load
  exact ⟨first,last,At,Gate,Once,Live,Meter,Read⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- On the original loaded square, run both existing packing passes and
    their original compute-entry row. Resume from the already certified
    loaded cut on the same board and meter; do not reload the packet. -/
private theorem mountedWarmSquare_nextC0Packed₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (e a : Nat) (R : Polynomial (ZMod p))
    (start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1))
    (n : Nat) (out : Fin (tapes₃ k+1) → Tape Bool) :
    let pay := warmSerialFixedFPayload₃ (k:=k) e a R none
    let L := 3*denseFieldSize pay+36
    let C := residentDenseSource k hk Hk
    let init := warmSquareLoaderView₃ hk out
    let loaded := residentDenseLoadReadyAt k hk pay
    WarmSquareC0Admitted₃ hk Hk start n out →
    (C.run L init=loaded ∧ ∀ j < L, C.step (C.run j init)≠none) →
    let M := warmSquareNextC0Machine₃ hk Hk
    let tag : SourceQ k hk → WarmResetPhase₃ k hk :=
      fun q => .inl (.inl (.inl (.inl (.inl q))))
    let m := rawWidth p
    ∃ (i : Nat) (cut last : Fin (tapes₃ k+1) → Tape Bool)
      (packed : Fin (residentDenseTapeCount k) → Tape Bool),
      let finish := residentDenseComputeEntryAt k hk loaded packed
      i≤residentDensePackingBudget m a (e+1) (e+1)+1 ∧
      M.run (n+L) start=(.inl (tag loaded.1),cut) ∧
      cut (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate L true) [] ∧
      WarmSquareSerialLive M i (.inl (tag loaded.1),cut) (.inl (tag finish.1),last) ∧
      WarmSquareSerialLive M (n+L+i) start (.inl (tag finish.1),last) ∧
      last (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate (L+i) true) [] ∧
      (∀ j, last (warmSquareEngineZeroAddr₃ k j)=finish.2 j) ∧
      (∀ v, packed ((residentDenseNumber k).symm (.inl (.inl 15,v)))=
        prepackedWordTape [] (radixPadded a (residentDenseCoefficients m e R)) v) ∧
      (∀ v, packed ((residentDenseNumber k).symm (.inl (.inl 16,v)))=
        prepackedWordTape [] (radixPadded a (residentDenseCoefficients m e R)) v) ∧
      ResidentDensePackedFrameAt k (fun j => loaded.2 j.succ.succ) packed ∧
      WarmSquareC0Frame₃ k out last := by
  intro pay L C init loaded Admitted Load M tag m
  obtain ⟨_,cut,_,_,_,AtLoad,MeterLoad,ReadLoad⟩ :=
    mountedWarmSquare_nextC0Load₃ hk Hk start n out pay Admitted Load
  let actual : FixedBitMultitape.Config (SourceQ k hk) (engineSpan k) :=
    (loaded.1,fun j => cut (warmSquareEngineZeroAddr₃ k j))
  have Read : actual=loaded := Prod.ext rfl (funext ReadLoad)
  let xs := residentDenseCoefficients m e R
  let width := List.replicate m false
  let pad := List.replicate a false
  let w := m+a
  have Shape (bs : List Bool) (B : bs ∈ xs) : bs.length=width.length := by
    change bs ∈ (((denseCoeffs R (e+1)).map ZMod.val).map (canonicalBits m)) at B
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp B
    rw [canonicalBits_length]
    simp only [width,List.length_replicate]
  have Pos : 0 < width.length := by
    simpa only [width,List.length_replicate,m,rawWidth] using
      (Nat.clog_pos (by decide : 1<2) (Fact.out : p.Prime).one_lt)
  obtain ⟨i,packed,Cost,Pack,PackLive,X,Y,Keep⟩ :=
    mountedResidentDensePackAfterLoadAt_withFrame k hk Hk
    xs xs width pad (canonicalBits w (2^w/p)) (canonicalBits (m+1) p)
    (List.replicate w false) (List.replicate (2*e+1) true) width actual Read Shape Shape Pos
  let finish := residentDenseComputeEntryAt k hk loaded packed
  have LPack : WarmSquareSerialLive C i loaded finish := by
    change WarmSquareSerialLive C i loaded (residentDenseComputeEntryAt k hk loaded packed)
    rw [← Read]
    exact ⟨Pack,PackLive⟩
  have Local : WarmSquareSerialLive C (L+i) init finish :=
    warmSquareSerial_join C Load LPack
  have LP : 0 < L+i := by
    dsimp only [L]
    omega
  obtain ⟨_,last,_,_,_,Both,Meter,ReadLast,Frame⟩ :=
    mountedWarmSquare_nextC0Prefix₃ hk Hk start n out (L+i) finish LP Admitted Local
  rw [← Nat.add_assoc] at Both
  have FromCut (j : Nat) :
      M.run j (.inl (tag loaded.1),cut)=M.run (n+L+j) start := by
    rw [FixedBitMultitape.run_add,AtLoad.1]
  have Suffix : WarmSquareSerialLive M i (.inl (tag loaded.1),cut) (.inl (tag finish.1),last) := by
    constructor
    · rw [FromCut]
      exact Both.1
    · intro j J
      rw [FromCut]
      exact Both.2 (n+L+j) (by omega)
  have Count : xs.length=e+1 := by simp [xs,residentDenseCoefficients,denseCoeffs]
  have Cap : i≤residentDensePackingBudget m a (e+1) (e+1)+1 := by
    simpa only [width,pad,List.length_replicate,Count] using Cost
  refine ⟨i,cut,last,packed,Cap,AtLoad.1,MeterLoad,Suffix,Both,Meter,ReadLast,?_,?_,?_,Frame⟩
  · intro v
    simpa only [pad,List.length_replicate,xs] using X v
  · intro v
    simpa only [pad,List.length_replicate,xs] using Y v
  · rw [← Read]
    exact Keep


/-- Continue with the literal already occupied meter. The outer
    wrapper only transports existing live native rows. -/
private theorem warmSquare_meteredSuffix₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (base ticks : Nat) (s u : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k))
    (Live : WarmSquareSerialLive (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe) ticks s u) :
    WarmSquareSerialLive (warmSquareNextC0Machine₃ hk Hk) ticks
      (.inl (.inl s.1),warmResetBank s.2 (Tape.mk₂ (List.replicate base true) []))
      (.inl (.inl u.1),warmResetBank u.2 (Tape.mk₂ (List.replicate (base+ticks) true) [])) := by
  let N := warmResetMachine₃ hk Hk
  let M := warmSquareNextC0Machine₃ hk Hk
  have P := mountedWarmEntry_meterLiveFrom₃ hk Hk s base ticks Live.2
  change WarmSquareSerialLive N ticks
    (.inl s.1,warmResetBank s.2 (Tape.mk₂ (List.replicate base true) []))
    (.inl ((warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).run ticks s).1,
      warmResetBank ((warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).run ticks s).2
        (Tape.mk₂ (List.replicate (base+ticks) true) [])) at P
  rw [Live.1] at P
  have Lift := warmSquareSerial_lift N M Sum.inl
    (fun E => warmSquareNextC0_nativeStep₃ hk Hk E) ticks
    (.inl s.1,warmResetBank s.2 (Tape.mk₂ (List.replicate base true) [])) P.2
  rw [P.1] at Lift
  exact Lift


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Finish this very C0 square on the meter-extended bank. The
    packed cut is the inlet of the arithmetic/drain suffix; neither
    the loader nor the packer is run from that inlet. -/
private theorem mountedWarmSquare_nextC0Done₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (e a : Nat) (R : Polynomial (ZMod p)) (Pad : 0<a) (Degree : R.natDegree≤e)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1))
    (n : Nat) (out : Fin (tapes₃ k+1) → Tape Bool) :
    let pay := warmSerialFixedFPayload₃ (k:=k) e a R none
    let L := 3*denseFieldSize pay+36
    let C := residentDenseSource k hk Hk
    let init := warmSquareLoaderView₃ hk out
    let loaded := residentDenseLoadReadyAt k hk pay
    WarmSquareC0Admitted₃ hk Hk start n out →
    WarmSquareSerialLive C L init loaded →
    let M := warmSquareNextC0Machine₃ hk Hk
    let tag : SourceQ k hk → WarmResetPhase₃ k hk :=
      fun q => .inl (.inl (.inl (.inl (.inl q))))
    let m := rawWidth p
    let w := m+a
    let bits := packFixedBlocks m ((denseCoeffs (R*R) (e+e+1)).map ZMod.val)
    ∃ (i j : Nat) (packed : Fin (residentDenseTapeCount k) → Tape Bool)
      (last finish : Fin (tapes₃ k+1) → Tape Bool),
      let entry := residentDenseComputeEntryAt k hk loaded packed
      i≤residentDensePackingBudget m a (e+1) (e+1)+1 ∧
      j≤residentOperandBudgetAt k (w*(e+1)) (w*(e+1)) w (m+1) w (e+e+1) m+(4*bits.length+6) ∧
      M.run (n+L+i) start=(.inl (tag entry.1),last) ∧
      WarmSquareSerialLive M j (.inl (tag entry.1),last) (.inl (tag (.inr .done)),finish) ∧
      WarmSquareSerialLive M (n+L+i+j) start (.inl (tag (.inr .done)),finish) ∧
      finish (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate (L+i+j) true) [] ∧
      finish (warmSquareEngineZeroAddr₃ k 0)=Tape.mk₁ (prepackedField bits) ∧
      finish (warmSerialC0Input₃ k)=Tape.mk₂ (bootWire (List.ofFn pay)).reverse [] ∧
      (∀ v, finish (warmSquareEngineZeroAddr₃ k (residentDenseOutputAddress k v))=
        prepackedWordTape [] bits v) ∧
      WarmSquareC0Frame₃ k out finish := by
  intro pay L C init loaded Admitted Load M tag m w bits
  obtain ⟨i,_,last,packed,BC,_,_,_,Pack,Meter,Read,X,Y,K,PackFrame⟩ :=
    mountedWarmSquare_nextC0Packed₃ hk Hk e a R start n out Admitted Load
  let entry := residentDenseComputeEntryAt k hk loaded packed
  let xs := residentDenseCoefficients m e R
  let payload := denseFieldPayload xs.flatten xs.flatten (canonicalBits w (2^w/p)) (canonicalBits (m+1) p)
    (List.replicate w false) (List.replicate (e+e+1) true) (List.replicate m false)
    (List.replicate m false) (List.replicate a false)
  let ref := residentDenseLoadReadyAt k hk payload
  have Count : e+e+1=2*e+1 := by omega
  have Pay : payload=pay := by
    simp only [payload,pay,warmSerialFixedFPayload₃,Count,xs,m,w]
  have Loaded : ref=loaded := congrArg (residentDenseLoadReadyAt k hk) Pay
  have K' : ResidentDensePackedFrameAt k (fun j => ref.2 j.succ.succ) packed := by
    rw [Loaded]
    exact K
  have Prime : 1<p := (Fact.out : Nat.Prime p).one_lt
  let : NeZero p := ⟨by omega⟩
  have Fits : p≤2^m := Nat.le_pow_clog (by decide) p
  obtain ⟨j,done,Cost,Run,Live,Tag,Esc,Spent,Residue⟩ :=
    mountedResidentDenseSquareAfterPackAt hk Hk m a e R Prime Fits Pad Degree Safe packed K' X Y
  have Native : WarmSquareSerialLive C j entry done := by
    change C.run j (residentDenseComputeEntryAt k hk ref packed)=done at Run
    change ∀ t < j, C.step (C.run t (residentDenseComputeEntryAt k hk ref packed))≠none at Live
    rw [Loaded] at Run Live
    exact ⟨Run,Live⟩
  let core : Fin (tapes₃ k) → Tape Bool := fun l => last l.castSucc
  let base := L+i
  have Source : (entry.1,fun t => core (oldAddress (oldAddress (engineAddress k 0 t))))=entry :=
    Prod.ext rfl (funext Read)
  obtain ⟨z,Warm,Alive,ReadEnd,EndFrame,Tail₂,Tail₃⟩ :=
    warmEntryC0_livePrefixWithFrame₃ hk Hk core entry.1 j done
      (by rw [Source]; exact Native.1) (by rw [Source]; exact Native.2)
  have Bank : warmResetBank core (Tape.mk₂ (List.replicate base true) [])=last := by
    funext l
    refine Fin.lastCases ?_ (fun u => ?_) l
    · simpa only [warmResetBank,Fin.lastCases_last,base] using Meter.symm
    · simp only [warmResetBank,Fin.lastCases_castSucc,core]
  let s : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (.inl (.inl (.inl (.inl entry.1))),core)
  let u : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (.inl (.inl (.inl (.inl done.1))),z)
  let finish := warmResetBank z (Tape.mk₂ (List.replicate (base+j) true) [])
  have Step := warmSquare_meteredSuffix₃ hk Hk base j s u ⟨Warm,Alive⟩
  change WarmSquareSerialLive M j
    (.inl (tag entry.1),warmResetBank core (Tape.mk₂ (List.replicate base true) []))
    (.inl (tag done.1),finish) at Step
  rw [Bank,Tag] at Step
  have End (t : Fin (engineSpan k)) : finish (warmSquareEngineZeroAddr₃ k t)=done.2 t := by
    change finish (oldAddress (oldAddress (engineAddress k 0 t))).castSucc=done.2 t
    simp only [finish,warmResetBank,Fin.lastCases_castSucc]
    exact ReadEnd t
  refine ⟨i,j,packed,last,finish,BC,Cost,Pack.1,Step,warmSquareSerial_join M Pack Step,?_,?_,?_,?_,?_⟩
  · simp only [finish,base,warmResetBank,Fin.lastCases_last]
  · exact (End 0).trans Esc
  · change finish (warmSquareEngineZeroAddr₃ k 1)=_
    change done.2 1=Tape.mk₂ (bootWire (List.ofFn payload)).reverse [] at Spent
    rw [Pay] at Spent
    exact (End 1).trans Spent
  · intro v
    exact (End (residentDenseOutputAddress k v)).trans (Residue v)
  · refine ⟨?_,PackFrame.tail.trans ?_⟩
    · intro t H
      have Q : warmSquarePriorBoard₃ k finish t=warmSquarePriorBoard₃ k last t := by
        change finish (oldAddress (oldAddress t)).castSucc=last (oldAddress (oldAddress t)).castSucc
        simp only [finish,warmResetBank,Fin.lastCases_castSucc]
        exact EndFrame t (warmSquareC0Away₃ t H)
      exact Q.trans (PackFrame.prior t H)
    · refine ⟨?_,?_⟩
      · intro t
        simp only [finish,warmResetBank,Fin.lastCases_castSucc]
        exact Tail₂ t
      · intro t T
        simp only [finish,warmResetBank,Fin.lastCases_castSucc]
        exact Tail₃ t T


/-- Readback at the literal C1 loader tag. The original C0 relay's
    stationary issue row is already included in its trace. -/
private structure WarmSquareIssued₃ (k e : Nat) (packet low high spent : List Bool)
    (loans : Fin 8 → List Bool) (next : Fin (tapes₃ k+1) → Tape Bool) : Prop where
  wire : warmSquarePriorBoard₃ k next (engineAddress k 1 1)=Tape.mk₁ packet
  dividend : ∀ v, warmSquarePriorBoard₃ k next (dividendAddress k v)=
    (prepackedWordTape low.reverse high v).move .left
  loanHeads : originalLoanHeads k loans (warmSquarePriorBoard₃ k next)
  c1 : ∀ t : Fin (engineSpan k), t≠1 →
    warmSquarePriorBoard₃ k next (engineAddress k 1 t)=Tape.mk₁ []
  mark : warmSquarePriorBoard₃ k next (wireMarksAddress k)=Tape.mk₁ (List.replicate packet.length true)
  high : ∀ v, warmSquarePriorBoard₃ k next (highMarksAddress k v)=
    prepackedWordTape (List.replicate e true) [] v
  tmp : ∀ v, warmSquarePriorBoard₃ k next (temporaryAddress k v)=prepackedWordTape [] [] v
  c2 : ∀ t : Fin (engineSpan k), warmSquarePriorBoard₃ k next (engineAddress k 2 t)=Tape.mk₁ []
  spent : next (warmSerialC0Input₃ k)=Tape.mk₂ spent.reverse []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The warmed square uses its actual markerReady resident owners. Its
    reached C0 answer enters the original C0-to-C1 relay once. -/
private theorem mountedWarmSquare_nextC1₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (e a : Nat) (R : Polynomial (ZMod p)) (he : 0<e) (ha : 0<a) (Degree : R.natDegree≤e)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1))
    (n : Nat) (out : Fin (tapes₃ k+1) → Tape Bool) (loans : Fin 8 → List Bool)
    (Owned : WarmSquareRelayOwners₃ k e loans (warmSquarePriorBoard₃ k out))
    (Width : loans 6=List.replicate (rawWidth p) false) :
    let pay := warmSerialFixedFPayload₃ (k:=k) e a R none
    let L := 3*denseFieldSize pay+36
    let C := residentDenseSource k hk Hk
    WarmSquareC0Admitted₃ hk Hk start n out →
    WarmSquareSerialLive C L (warmSquareLoaderView₃ hk out) (residentDenseLoadReadyAt k hk pay) →
    let M := warmSquareNextC0Machine₃ hk Hk
    let tag : Phase k hk → WarmResetPhase₃ k hk := fun q => .inl (.inl (.inl (.inl q)))
    let m := rawWidth p
    let w := m+a
    let cs := denseCoeffs (R*R) (e+e+1)
    let enc := fun c : ZMod p => canonicalBits m c.val
    let low := ((cs.take (e+1)).map enc).flatten
    let blocks := (cs.drop (e+1)).reverse.map enc
    let raw := low++(blocks.flatMap List.reverse).reverse
    let packet := bootWire (blocks.flatten::List.ofFn loans)
    let localTicks := raw.length+1+(3*(loans 6).length+4)*blocks.length+
      (2+listedFieldTicks loans (List.finRange 8))+(packet.length+2)
    ∃ (i j r : Nat) (done next : Fin (tapes₃ k+1) → Tape Bool),
      i≤residentDensePackingBudget m a (e+1) (e+1)+1 ∧
      j≤residentOperandBudgetAt k (w*(e+1)) (w*(e+1)) w (m+1) w (e+e+1) m+(4*raw.length+6) ∧
      r≤prepackedFieldTicks raw+2+(localTicks+1) ∧
      M.run (n+L+i+j) start=(.inl (tag (.inl (.inr .done))),done) ∧
      WarmSquareSerialLive M r (.inl (tag (.inl (.inr .done))),done) (.inl (tag (nextStart k hk)),next) ∧
      WarmSquareSerialLive M (n+L+i+j+r) start (.inl (tag (nextStart k hk)),next) ∧
      next (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate (L+i+j+r) true) [] ∧
      WarmSquareIssued₃ k e packet low ((blocks.flatMap List.reverse).reverse)
        (bootWire (List.ofFn pay)) loans next ∧
      WarmSquareTailFrame₃ k out next := by
  intro pay L C Admitted Load M tag m w cs enc low blocks raw packet localTicks
  obtain ⟨i,j,_,_,done,BC,Cost,_,_,Done,Meter,Esc,Spent,_,FC⟩ :=
    mountedWarmSquare_nextC0Done₃ hk Hk e a R ha Degree Safe start n out Admitted Load
  let b := warmSquarePriorBoard₃ k done
  have H := Owned.throughC0 FC
  have Len : blocks.length=e := by
    simp only [blocks,List.length_map,List.length_reverse,List.length_drop,cs,denseCoeffs,
      List.length_map,List.length_range]
    omega
  have HN : blocks≠[] := by intro E; rw [E,List.length_nil] at Len; omega
  have WidthN : loans 6≠[] := by
    intro E
    have H := (Fact.out : Nat.Prime p).one_lt
    have Pos : 0<m := Nat.clog_pos (by decide) H
    have Z := congrArg List.length (Width.symm.trans E)
    rw [List.length_replicate,List.length_nil] at Z
    omega
  have Lens (xs : List Bool) (X : xs ∈ blocks) : xs.length=(loans 6).length := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp X
    rw [Width,List.length_replicate]
    exact canonicalBits_length _ _
  have Raw : packFixedBlocks m (cs.map ZMod.val)=raw :=
    fixedMonic_packed_listing (R*R) m (e+e+1) (e+1)
  have Answer : b (engineAddress k 0 0)=Tape.mk₁ (prepackedField raw) :=
    Esc.trans (congrArg (fun bits => Tape.mk₁ (prepackedField bits)) Raw)
  obtain ⟨r,b₁,BR,Run,Live,Packet,Ahead,Loans,C1,Mark,Marks,Tmp,C2,Input⟩ :=
    firstRelay_uniform_retained hk Hk b low blocks loans HN WidthN Lens Answer H.dividend H.tmp
      (fun v => by rw [Len]; exact H.high v) H.loanHeads (H.peers 1 (by decide) 1) H.mark
  let core : Fin (tapes₃ k) → Tape Bool := fun l => done l.castSucc
  let base := L+i+j
  let s : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (.inl (.inl (.inl (.inl (.inr .done)))),core)
  obtain ⟨z,Warm,Alive,Read,Tail₂,Tail₃⟩ :=
    warmEntryPrior_livePrefix₃ hk Hk core (.inl (.inr .done)) r (nextStart k hk,b₁) Run Live
  let u : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (.inl (.inl (.inl (nextStart k hk))),z)
  let next := warmResetBank z (Tape.mk₂ (List.replicate (base+r) true) [])
  have Bank : warmResetBank core (Tape.mk₂ (List.replicate base true) [])=done := by
    funext l
    refine Fin.lastCases ?_ (fun t => ?_) l
    · simpa only [warmResetBank,Fin.lastCases_last,base] using Meter.symm
    · simp only [warmResetBank,Fin.lastCases_castSucc,core]
  have Step := warmSquare_meteredSuffix₃ hk Hk base r s u ⟨Warm,Alive⟩
  change WarmSquareSerialLive M r
    (.inl (tag (.inl (.inr .done))),warmResetBank core (Tape.mk₂ (List.replicate base true) []))
    (.inl (tag (nextStart k hk)),next) at Step
  rw [Bank] at Step
  have View : warmSquarePriorBoard₃ k next=b₁ := by
    funext t
    change next (oldAddress (oldAddress t)).castSucc=b₁ t
    simp only [next,warmResetBank,Fin.lastCases_castSucc]
    exact Read t
  refine ⟨i,j,r,done,next,BC,?_,BR,Done.1,Step,warmSquareSerial_join M Done Step,?_,?_,?_⟩
  · rw [← Raw]
    exact Cost
  · simp only [next,warmResetBank,Fin.lastCases_last,base]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [View]
      exact Packet
    · rw [View]
      exact Ahead
    · rw [View]
      exact Loans
    · intro t T
      rw [View]
      exact (C1 t T).trans (H.peers 1 (by decide) t)
    · rw [View]
      exact Mark
    · rw [View,← Len]
      exact Marks
    · rw [View]
      exact Tmp
    · intro t
      rw [View]
      exact (C2 t).trans (H.peers 2 (by decide) t)
    · change warmSquarePriorBoard₃ k next (engineAddress k 0 1)=_
      rw [View,Input]
      exact Spent
  · refine FC.tail.trans ⟨?_,?_⟩
    · intro t
      simp only [next,warmResetBank,Fin.lastCases_castSucc]
      exact Tail₂ t
    · intro t T
      simp only [next,warmResetBank,Fin.lastCases_castSucc]
      exact Tail₃ t T


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The issued warm square starts the original C1 product on the same
    meter-extended bank. Stop at C1's answer, before the C2 relay. -/
private theorem mountedWarmSquare_nextC1Product₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (R B : Polynomial (ZMod p))
    (he : 0<e) (ha : 0<a) (Degree : R.natDegree≤e) (DB : B.natDegree≤e-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1))
    (n : Nat) (out : Fin (tapes₃ k+1) → Tape Bool) (Fword : List Bool)
    (FKeep : WarmSquareFKeep₃ k e Fword out) :
    let m := rawWidth p
    let w := m+a
    let h := 2*e-1
    let seed := canonicalBits w (2^w/p)
    let div := canonicalBits (m+1) p
    let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
    let loans := warmSerialOldLoans₃ p e a (pad B (e-1))
    let pay := warmSerialFixedFPayload₃ (k:=k) e a R none
    let L := 3*denseFieldSize pay+36
    let C := residentDenseSource k hk Hk
    WarmSquareRelayOwners₃ k e loans (warmSquarePriorBoard₃ k out) →
    WarmSquareC0Admitted₃ hk Hk start n out →
    WarmSquareSerialLive C L (warmSquareLoaderView₃ hk out) (residentDenseLoadReadyAt k hk pay) →
    let M := warmSquareNextC0Machine₃ hk Hk
    let tag : Phase k hk → WarmResetPhase₃ k hk := fun q => .inl (.inl (.inl (.inl q)))
    let exit : Phase k hk := .inr (.inr (.inr .done))
    let cs := denseCoeffs (R*R) (e+e+1)
    let enc := fun c : ZMod p => canonicalBits m c.val
    let low := ((cs.take (e+1)).map enc).flatten
    let blocks := (cs.drop (e+1)).reverse.map enc
    let high := (blocks.flatMap List.reverse).reverse
    let raw := low++high
    let packet := bootWire (blocks.flatten::List.ofFn loans)
    let localTicks := raw.length+1+(3*(loans 6).length+4)*blocks.length+
      (2+listedFieldTicks loans (List.finRange 8))+(packet.length+2)
    let U := PrimeFieldFactorization.PublicFactorOutputCodec.ofDense ((cs.drop (e+1)).reverse)
    let bits := packFixedBlocks m ((denseCoeffs (U*B) h).map ZMod.val)
    let payload := denseFieldPayload (pad U (e-1)) (pad B (e-1)) seed div
      (List.replicate w false) (List.replicate h true)
      (List.replicate m false) (List.replicate m false) (List.replicate a false)
    let budget := residentDensePackingBudget m a (e-1+1) (e-1+1)+1+
      residentOperandBudgetAt k (w*(e-1+1)) (w*(e-1+1)) seed.length div.length w h m
    ∃ (i j r t : Nat) (next finish : Fin (tapes₃ k+1) → Tape Bool),
      i≤residentDensePackingBudget m a (e+1) (e+1)+1 ∧
      j≤residentOperandBudgetAt k (w*(e+1)) (w*(e+1)) w (m+1) w (e+e+1) m+(4*raw.length+6) ∧
      r≤prepackedFieldTicks raw+2+(localTicks+1) ∧
      t≤3*denseFieldSize payload+36+budget+(4*bits.length+6) ∧
      WarmSquareSerialLive M t (.inl (tag (nextStart k hk)),next) (.inl (tag exit),finish) ∧
      WarmSquareSerialLive M (n+L+i+j+r+t) start (.inl (tag exit),finish) ∧
      finish (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate (L+i+j+r+t) true) [] ∧
      warmSquarePriorBoard₃ k finish (engineAddress k 1 0)=Tape.mk₁ (prepackedField bits) ∧
      WarmSquareIssued₃ k e packet low high (bootWire (List.ofFn pay)) loans next ∧
      WarmSquareFKeep₃ k e Fword finish ∧
      ∀ q : Fin (tapeCount k), q.val < engineSpan k ∨ 2*engineSpan k ≤ q.val →
        warmSquarePriorBoard₃ k finish q=warmSquarePriorBoard₃ k next q := by
  intro m w h seed div pad loans pay L C Owned Admitted Load M tag exit
    cs enc low blocks high raw packet localTicks U bits payload budget
  have Width : loans 6=List.replicate m false := rfl
  obtain ⟨i,j,r,_,next,BC,Cost,BR,_,_,Relayed,Meter,Issued,Tail⟩ :=
    mountedWarmSquare_nextC1₃ hk Hk e a R he ha Degree Safe start n out loans Owned
      Width Admitted Load
  have Prime : 1<p := (Fact.out : Nat.Prime p).one_lt
  let : NeZero p := ⟨by omega⟩
  have Pos : 0<m := Nat.clog_pos (by decide) Prime
  have Fit : p≤2^m := Nat.le_pow_clog (by decide) p
  have Small : m+1≤w := by dsimp [w]; omega
  have S₁ : (e-1+1)*(p-1)^2<2^w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : e-1+1≤e+1)) Safe
  have Seed : ReciprocalCertificate p w (represented id seed) :=
    (canonicalReciprocalCertificate Prime w).2
  have DivP : represented id div=p := by
    have Fit' : p<2^(m+1) := by
      rw [pow_succ]
      have H := Nat.two_pow_pos m
      omega
    unfold div canonicalBits
    rw [represented_map]
    exact (encode_read (m+1) p 0 0 Fit' (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  let h₁ := e-1+(e-1)+1
  have N : h₁=h := by dsimp [h₁,h]; omega
  have H₁ : 1≤h₁ := by dsimp only [h₁]; omega
  have SF : seed.length≤(2*w)*h₁ := by
    rw [show seed.length=w from canonicalBits_length _ _]
    exact (by omega : w≤2*w).trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*w) H₁)
  have DF : div.length≤h₁*w := by
    rw [show div.length=m+1 from canonicalBits_length _ _]
    exact Small.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right w H₁)
  obtain ⟨DU,_,_,_,ReadU,_⟩ := fixedMonic_handoff_reads e he (R*R) (U*B)
  have DegreeU : U.natDegree≤e-1 := by
    simpa only [U,cs,show e+e+1=2*e+1 by omega] using DU
  have EW : e-1+1=e := by omega
  have UWire : blocks.flatten=pad U (e-1) := by
    change (((cs.drop (e+1)).reverse).map enc).flatten=_
    have Read : denseCoeffs U e=(cs.drop (e+1)).reverse := by
      simpa only [U,cs,show e+e+1=2*e+1 by omega] using ReadU
    rw [← Read]
    simp only [pad,residentDenseCoefficients,List.map_map,Function.comp_def,enc,EW]
  have Packet : packet=bootWire (List.ofFn payload) := by
    change bootWire (blocks.flatten::List.ofFn loans)=_
    rw [UWire]
    rfl
  let b := warmSquarePriorBoard₃ k next
  obtain ⟨t,z,_,Cap,Run,Live,_,Answer,NativeFrame,_,_⟩ :=
    c1_product_uniform hk Hk e U B m a m seed div Pos Fit DegreeU DB S₁ Small Prime Fit
      SF DF DivP Seed b (by rw [show e-1+(e-1)+1=h from N,← Packet]; exact Issued.wire) Issued.c1
  let base := L+i+j+r
  let core : Fin (tapes₃ k) → Tape Bool := fun l => next l.castSucc
  obtain ⟨z₃,Run₃,Live₃,Read₃,Tail₂,Tail₃⟩ :=
    warmEntryPrior_livePrefix₃ hk Hk core (nextStart k hk) t (exit,z) Run Live
  let s : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (.inl (.inl (.inl (nextStart k hk))),core)
  let u : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (.inl (.inl (.inl exit)),z₃)
  let finish := warmResetBank z₃ (Tape.mk₂ (List.replicate (base+t) true) [])
  have Bank : warmResetBank core (Tape.mk₂ (List.replicate base true) [])=next := by
    funext l
    refine Fin.lastCases ?_ (fun q => ?_) l
    · simpa only [warmResetBank,Fin.lastCases_last,base] using Meter.symm
    · simp only [warmResetBank,Fin.lastCases_castSucc,core]
  have Step := warmSquare_meteredSuffix₃ hk Hk base t s u ⟨Run₃,Live₃⟩
  change WarmSquareSerialLive M t
    (.inl (tag (nextStart k hk)),warmResetBank core (Tape.mk₂ (List.replicate base true) []))
    (.inl (tag exit),finish) at Step
  rw [Bank] at Step
  have FinalTail : WarmSquareTailFrame₃ k next finish := by
    refine ⟨?_,?_⟩
    · intro q
      simp only [finish,warmResetBank,Fin.lastCases_castSucc]
      exact Tail₂ q
    · intro q Q
      simp only [finish,warmResetBank,Fin.lastCases_castSucc]
      exact Tail₃ q Q
  have View (q : Fin (tapeCount k)) : warmSquarePriorBoard₃ k finish q=z q := by
    change finish (oldAddress (oldAddress q)).castSucc=z q
    simp only [finish,warmResetBank,Fin.lastCases_castSucc]
    exact Read₃ q
  refine ⟨i,j,r,t,next,finish,BC,Cost,BR,?_,Step,warmSquareSerial_join M Relayed Step,
    ?_,?_,Issued,FKeep.through (Tail.trans FinalTail),?_⟩
  · dsimp only [budget,payload,bits]
    rw [← N]
    exact Cap
  · simp only [finish,warmResetBank,Fin.lastCases_last,base]
  · rw [View]
    dsimp only [bits]
    rw [← N]
    exact Answer
  · intro q Q
    rw [View]
    apply NativeFrame
    change (if H : 1*engineSpan k≤q.val ∧ q.val<1*engineSpan k+engineSpan k then
      some (⟨q.val-1*engineSpan k,by omega⟩ : Fin (engineSpan k)) else none)=none
    rw [dite_eq_right (by omega)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Resume the live C1 answer with the real C2 relay. The original C2
    `.issue` row belongs to this interval; no C2 engine row does. -/
private theorem mountedWarmSquare_c1ToC2₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e : Nat) (he : 0<e) (P : Polynomial (ZMod p))
    (start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1))
    (paid base : Nat) (issued done : Fin (tapes₃ k+1) → Tape Bool)
    (loans : Fin 8 → List Bool) (Fword packet₁ loA hiA spent : List Bool)
    (Width : loans 6=List.replicate (rawWidth p) false)
    (Issued : WarmSquareIssued₃ k e packet₁ loA hiA spent loans issued)
    (FKeep : WarmSquareFKeep₃ k e Fword done)
    (Frame : ∀ q : Fin (tapeCount k), q.val < engineSpan k ∨ 2*engineSpan k ≤ q.val →
      warmSquarePriorBoard₃ k done q=warmSquarePriorBoard₃ k issued q)
    (Meter : done (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate base true) []) :
    let M := warmSquareNextC0Machine₃ hk Hk
    let tag : Phase₂ k hk → WarmResetPhase₃ k hk := fun q => .inl (.inl (.inl q))
    let m := rawWidth p
    let h := 2*e-1
    let cs := denseCoeffs P h
    let enc := fun c : ZMod p => canonicalBits m c.val
    let blocks := (cs.take e).map enc
    let _high := ((cs.drop e).map enc).flatten
    let bits := packFixedBlocks m (cs.map ZMod.val)
    let l₂ := fixedFSecondLoans loans Fword (2*e+1)
    let packet := bootWire (l₂ 0 :: blocks.reverse.flatten :: secondSuffix.map l₂)
    let scanTicks := blocks.length*(2*(l₂ 6).length+3)+2
    let appendixTicks :=
      (3*(l₂ 0).length+3)+(3*(l₂ 6).length+4)*blocks.reverse.length+
        (2+listedFieldTicks l₂ secondSuffix)
    let r := fun i : Nat => (((2*packet₁.length+4)+(i+1))+scanTicks)+appendixTicks+(packet.length+2+1)
    WarmSquareSerialLive M paid start (.inl (tag (afterC1 k hk)),done) →
    warmSquarePriorBoard₃ k done (engineAddress k 1 0)=Tape.mk₁ (prepackedField bits) →
    ∃ (i : Nat) (next : Fin (tapes₃ k+1) → Tape Bool),
      i≤prepackedFieldTicks bits ∧
      WarmSquareSerialLive M (r i) (.inl (tag (afterC1 k hk)),done)
        (.inl (tag (nextStart₂ k hk)),next) ∧
      WarmSquareSerialLive M (paid+r i) start (.inl (tag (nextStart₂ k hk)),next) ∧
      next (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate (base+r i) true) [] ∧
      warmSquarePriorBoard₃ k next (engineAddress k 2 1)=Tape.mk₁ packet ∧
      (∀ j : Fin (engineSpan k), j≠1 → warmSquarePriorBoard₃ k next (engineAddress k 2 j)=Tape.mk₁ []) ∧
      warmSquarePriorBoard₃ k next (wireMarksAddress k)=Tape.mk₁ (List.replicate packet.length true) ∧
      (∀ v, warmSquarePriorBoard₃ k next (dividendAddress k v)=
        (prepackedWordTape loA.reverse hiA v).move .left) ∧
      (∀ v, warmSquarePriorBoard₃ k next (highMarksAddress k v)=
        prepackedWordTape (List.replicate e true) [] v) ∧
      originalLoanHeads k loans (warmSquarePriorBoard₃ k next) ∧
      (∀ v, next (oldAddress (divisorAddress k v)).castSucc=prepackedWordTape [] Fword v) ∧
      (∀ v, next (oldAddress (c2CountAddress k v)).castSucc=
        prepackedWordTape [] (List.replicate (2*e+1) true) v) ∧
      (∀ (j : Fin 7), j=4 ∨ j=5 ∨ j=6 → ∀ v, next (address₃ k j v).castSucc=Tape.mk₁ []) ∧
      next (warmSerialC0Input₃ k)=Tape.mk₂ spent.reverse [] := by
  intro M tag m h cs enc blocks high bits l₂ packet scanTicks appendixTicks r Before Answer
  let core : Fin (tapes₃ k) → Tape Bool := fun l => done l.castSucc
  let b : Fin (tapes k) → Tape Bool := fun l => core (oldAddress l)
  have Outer (j : Fin (tapeCount k)) (H : 3*engineSpan k≤j.val) :
      b (oldAddress j)=warmSquarePriorBoard₃ k issued j :=
    Frame j (Or.inr (by omega))
  have Peer (j : Fin (engineSpan k)) : b (oldAddress (engineAddress k 2 j))=Tape.mk₁ [] := by
    refine (Frame _ (Or.inr ?_)).trans (Issued.c2 j)
    change 2*engineSpan k≤2*engineSpan k+j.val
    omega
  have Mark : b (oldAddress (wireMarksAddress k))=Tape.mk₁ (List.replicate packet₁.length true) :=
    (Outer _ (by change 3*engineSpan k≤3*engineSpan k+22; omega)).trans Issued.mark
  have A (v : Bool) : b (oldAddress (dividendAddress k v))=
      (prepackedWordTape loA.reverse hiA v).move .left := by
    refine (Outer _ ?_).trans (Issued.dividend v)
    cases v
    · change 3*engineSpan k≤3*engineSpan k+16
      omega
    · change 3*engineSpan k≤3*engineSpan k+17
      omega
  have Tmp (v : Bool) : b (oldAddress (temporaryAddress k v))=prepackedWordTape [] [] v := by
    refine (Outer _ ?_).trans (Issued.tmp v)
    cases v
    · change 3*engineSpan k≤3*engineSpan k+18
      omega
    · change 3*engineSpan k≤3*engineSpan k+19
      omega
  have Old : originalLoanHeads k loans (fun j => b (oldAddress j)) := by
    intro i v
    refine (Outer _ ?_).trans (Issued.loanHeads i v)
    cases v
    · change 3*engineSpan k≤3*engineSpan k+(2*i.val+0)
      omega
    · change 3*engineSpan k≤3*engineSpan k+(2*i.val+1)
      omega
  have Input : b (oldAddress (engineAddress k 0 1))=Tape.mk₂ spent.reverse [] := by
    refine (Frame _ (Or.inl ?_)).trans Issued.spent
    change 0*engineSpan k+1 % engineSpan k<engineSpan k
    rw [Nat.zero_mul,Nat.zero_add]
    exact Nat.mod_lt _ (by unfold engineSpan; omega)
  have Len : blocks.length=e := by
    simp only [blocks,List.length_map,List.length_take,cs,denseCoeffs,List.length_range,
      Nat.min_eq_left (show e≤h by dsimp [h]; omega)]
  have Count (v : Bool) : b (oldAddress (highMarksAddress k v))=
      prepackedWordTape (List.replicate blocks.length true) [] v := by
    rw [Len]
    refine (Outer _ ?_).trans (Issued.high v)
    cases v
    · change 3*engineSpan k≤3*engineSpan k+20
      omega
    · change 3*engineSpan k≤3*engineSpan k+21
      omega
  have Lengths (xs : List Bool) (H : xs ∈ blocks) : xs.length=(loans 6).length := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp H
    rw [Width,List.length_replicate]
    exact canonicalBits_length _ _
  have Pos : blocks.flatten≠[] := by
    intro H
    cases L : blocks with
    | nil => rw [L,List.length_nil] at Len; omega
    | cons x xs =>
      have K := List.flatten_eq_nil_iff.mp H x (by rw [L]; simp)
      have W := Lengths x (by rw [L]; simp)
      rw [K,List.length_nil,Width,List.length_replicate] at W
      have Mp : 0<m := Nat.clog_pos (by decide) (Fact.out : Nat.Prime p).one_lt
      omega
  have Pack : bits=blocks.flatten++high := by
    have H := fixedMonic_packed_listing P m h e
    dsimp only at H
    rw [List.flatMap_def,← List.flatten_reverse,List.map_reverse,List.reverse_reverse] at H
    exact H
  obtain ⟨i,z,Cap,Relay,Wire,AtMark,F,Long,KeptA,KeptPeer,CountOut,Loans,KeptInput⟩ :=
    secondRelay_fixedF_atC1 hk Hk b packet₁.length (2*e+1) blocks high loans Fword Lengths Pos
      Mark (by rw [← Pack]; exact Answer) (fun v => by cases v <;> exact FKeep.quotient _)
      Tmp Count (Peer 1) Old FKeep.divisor FKeep.count
  obtain ⟨z₃,Run₃,Live₃,Read₃,Tail₃⟩ :=
    warmEntrySecond_livePrefix₃ hk Hk core (afterC1 k hk) (r i) (nextStart₂ k hk,z) Relay
  let s : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (.inl (.inl (afterC1 k hk)),core)
  let u : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (.inl (.inl (nextStart₂ k hk)),z₃)
  let next := warmResetBank z₃ (Tape.mk₂ (List.replicate (base+r i) true) [])
  have Bank : warmResetBank core (Tape.mk₂ (List.replicate base true) [])=done := by
    funext l
    refine Fin.lastCases ?_ (fun q => ?_) l
    · simpa only [warmResetBank,Fin.lastCases_last] using Meter.symm
    · simp only [warmResetBank,Fin.lastCases_castSucc,core]
  have Step := warmSquare_meteredSuffix₃ hk Hk base (r i) s u ⟨Run₃,Live₃⟩
  change WarmSquareSerialLive M (r i)
    (.inl (tag (afterC1 k hk)),warmResetBank core (Tape.mk₂ (List.replicate base true) []))
    (.inl (tag (nextStart₂ k hk)),next) at Step
  rw [Bank] at Step
  have View (j : Fin (tapes k)) : next (oldAddress j).castSucc=z j := by
    simp only [next,warmResetBank,Fin.lastCases_castSucc]
    exact Read₃ j
  have Prior (j : Fin (tapeCount k)) : warmSquarePriorBoard₃ k next j=z (oldAddress j) :=
    View (oldAddress j)
  refine ⟨i,next,?_,Step,warmSquareSerial_join M Before Step,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_⟩
  · rw [Pack]
    exact Cap
  · simp only [next,warmResetBank,Fin.lastCases_last]
  · exact (Prior _).trans Wire
  · intro j J
    exact (Prior _).trans ((KeptPeer j J).trans (Peer j))
  · exact (Prior _).trans AtMark
  · intro v
    exact (Prior _).trans ((KeptA v).trans (A v))
  · intro v
    exact (Prior _).trans (by rw [← Len]; exact CountOut v)
  · intro j v
    exact (Prior _).trans (Loans j v)
  · intro v
    exact (View _).trans (F v)
  · intro v
    exact (View _).trans (Long v)
  · intro j J v
    have H : tapes k ≤ (address₃ k j v).val := by
      rcases J with rfl|rfl|rfl <;> cases v <;> exact Nat.le_add_right _ _
    change next (address₃ k j v).castSucc=Tape.mk₁ []
    simp only [next,warmResetBank,Fin.lastCases_castSucc]
    exact (Tail₃ _ H).trans (FKeep.returns j J v)
  · exact (Prior (engineAddress k 0 1)).trans (KeptInput.trans Input)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Start C2 on the escaped wire actually returned by the warm second
    relay. Retain the C2 cut, then take the original packed return and
    its carry-admission row on this same metered bank. -/
private theorem mountedWarmSquare_c2ToProbe₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (e a : Nat) (he : 0<e) (ha : 0<a) (R F B : Polynomial (ZMod p))
    (Degree : R.natDegree≤e) (MonicF : F.Monic) (DegreeF : F.natDegree=e+1)
    (InverseB : (Polynomial.X^e : Polynomial (ZMod p)) ∣ F.reflect (e+1)*B-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1))
    (paid base : Nat) (on : Fin (tapes₃ k+1) → Tape Bool) (spent : List Bool) :
    let M := warmSquareNextC0Machine₃ hk Hk
    let tag : Phase₃ k hk ⊕ WarmCarry₃ → WarmSquareSerialTag₃ k hk := fun q => .inl (.inl q)
    let m := rawWidth p
    let w := m+a
    let n := 2*e+1
    let h := 2*e-1
    let seed := canonicalBits w (2^w/p)
    let div := canonicalBits (m+1) p
    let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
    let xs := denseCoeffs (R*R) n
    let enc := fun c : ZMod p => canonicalBits m c.val
    let low := rawCoefficients (xs.take (e+1))
    let high := (((xs.drop (e+1)).reverse.map enc).flatMap List.reverse).reverse
    let U := PrimeFieldFactorization.PublicFactorOutputCodec.ofDense ((xs.drop (e+1)).reverse)
    let pc := denseCoeffs (U*B) h
    let blocks := (pc.take e).map enc
    let Q := PrimeFieldFactorization.PublicFactorOutputCodec.ofDense ((pc.take e).reverse)
    let ys := denseCoeffs (F*Q) n
    let zs := xs.zipWith (· - ·) ys
    let bits := packFixedBlocks m (ys.map ZMod.val)
    let loans := warmSerialOldLoans₃ p e a (pad B (e-1))
    let l₂ := fixedFSecondLoans loans (pad F (e+1)) n
    let packet := bootWire (l₂ 0 :: blocks.reverse.flatten :: secondSuffix.map l₂)
    let payload := denseFieldPayload (pad F (e+1)) (pad Q (e-1)) seed div
      (List.replicate w false) (List.replicate n true)
      (List.replicate m false) (List.replicate m false) (List.replicate a false)
    let budget := residentDensePackingBudget m a (e+1+1) (e-1+1)+1+
      residentOperandBudgetAt k (w*(e+1+1)) (w*(e-1+1)) seed.length div.length w n m
    WarmSquareSerialLive M paid start (tag (.inl (.inl (nextStart₂ k hk))),on) →
    on (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate base true) [] →
    warmSquarePriorBoard₃ k on (engineAddress k 2 1)=Tape.mk₁ packet →
    (∀ j : Fin (engineSpan k), j≠1 → warmSquarePriorBoard₃ k on (engineAddress k 2 j)=Tape.mk₁ []) →
    (∀ v, warmSquarePriorBoard₃ k on (dividendAddress k v)=
      (prepackedWordTape low.reverse high v).move .left) →
    (∀ v, warmSquarePriorBoard₃ k on (highMarksAddress k v)=
      prepackedWordTape (List.replicate e true) [] v) →
    originalLoanHeads k loans (warmSquarePriorBoard₃ k on) →
    (∀ (j : Fin 7), j=4 ∨ j=5 ∨ j=6 → ∀ v, on (address₃ k j v).castSucc=Tape.mk₁ []) →
    on (warmSerialC0Input₃ k)=Tape.mk₂ spent.reverse [] →
    ∃ (t rA rZ i : Nat) (done out : Fin (tapes₃ k+1) → Tape Bool),
      let d := (low.length+1+rA+1+rZ+1)+i+1
      t≤3*denseFieldSize payload+36+budget+(4*bits.length+6) ∧
      rA≤(2*m+4)*n+1 ∧ rZ≤(2*m+4)*n+1 ∧
      i≤(paddedCoefficients xs).length+3+
        n*(1+(PublicRemainderCancel.diffCost (PublicNonmonicPowerIngress.mountedWidth p)+1)) ∧
      WarmSquareSerialLive M t (tag (.inl (.inl (nextStart₂ k hk))),on)
        (tag (.inl (.inl (afterC2 k hk))),done) ∧
      (∀ v, done (address₃ k 1 v).castSucc=prepackedWordTape [] (rawCoefficients ys) v) ∧
      WarmSquareSerialLive M (d+1) (tag (.inl (.inl (afterC2 k hk))),done) (tag (.inr .probe),out) ∧
      WarmSquareSerialLive M (paid+t+(d+1)) start (tag (.inr .probe),out) ∧
      out (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate (base+t+(d+1)) true) [] ∧
      PrimeFieldFactorization.PublicFactorOutputCodec.ofDense zs=(R*R)%ₘ F ∧
      (∀ v, out (outputAddress₃ k v).castSucc=macPackedTape ⟨(paddedCoefficients zs).reverse,[]⟩ v) ∧
      (∀ v, out (address₃ k 5 v).castSucc=macPackedTape ⟨(paddedCoefficients ys).reverse,[]⟩ v) ∧
      (∀ v, warmSquarePriorBoard₃ k out (highMarksAddress k v)=prepackedWordTape (List.replicate e true) [] v) ∧
      (∀ v, out (address₃ k 6 v).castSucc=Tape.mk₁ []) ∧
      out (warmSerialC0Input₃ k)=Tape.mk₂ spent.reverse [] ∧
      WarmSerialOldFrame₃ k (fun j => on j.castSucc) (fun j => out j.castSucc) := by
  intro M tag m w n h seed div pad xs enc low high U pc blocks Q ys zs bits loans l₂ packet payload budget
    Before Meter Wire Peers OldA OldCount OldLoans Blank Spent
  have Prime : 1<p := (Fact.out : Nat.Prime p).one_lt
  let : NeZero p := ⟨by omega⟩
  have Pos : 0<m := Nat.clog_pos (by decide) Prime
  have Fit : p≤2^m := Nat.le_pow_clog (by decide) p
  have Small : m+1≤w := by dsimp [w]; omega
  have S₂ : (min (e+1) (e-1)+1)*(p-1)^2<2^w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by
      have H := Nat.min_le_right (e+1) (e-1)
      omega)) Safe
  have Seed : ReciprocalCertificate p w (represented id seed) :=
    (canonicalReciprocalCertificate Prime w).2
  have DivP : represented id div=p := by
    have Fit' : p<2^(m+1) := by
      rw [pow_succ]
      have H := Nat.two_pow_pos m
      omega
    unfold div canonicalBits
    rw [represented_map]
    exact (encode_read (m+1) p 0 0 Fit' (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  let n₂ := e+1+(e-1)+1
  have N : n₂=n := by dsimp [n₂,n]; omega
  have Np : 1≤n₂ := by dsimp only [n₂]; omega
  have SF : seed.length≤(2*w)*n₂ := by
    rw [show seed.length=w from canonicalBits_length _ _]
    exact (by omega : w≤2*w).trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*w) Np)
  have DF : div.length≤n₂*w := by
    rw [show div.length=m+1 from canonicalBits_length _ _]
    exact Small.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right w Np)
  obtain ⟨_,High,DQ,Qread,_,ReadQ⟩ := fixedMonic_handoff_reads e he (R*R) (U*B)
  have EW : e-1+1=e := by omega
  have QWire : blocks.reverse.flatten=pad Q (e-1) := by
    rw [show blocks.reverse=((pc.take e).reverse.map enc) by simp [blocks,List.map_reverse]]
    have Read : denseCoeffs Q e=(pc.take e).reverse := ReadQ
    rw [← Read]
    simp only [pad,residentDenseCoefficients,List.map_map,Function.comp_def,enc,EW]
  have Packet : packet=bootWire (List.ofFn payload) := by
    change bootWire (l₂ 0 :: blocks.reverse.flatten :: secondSuffix.map l₂)=_
    rw [QWire]
    rfl
  let core : Fin (tapes₃ k) → Tape Bool := fun l => on l.castSucc
  let b : Fin (tapes k) → Tape Bool := fun l => core (oldAddress l)
  obtain ⟨t,z,_,Cap,Run,Live,_,_,FQ,Frame⟩ :=
    c2_product_uniform hk Hk e F Q m a m seed div Pos Fit DegreeF.le DQ S₂ Small Prime Fit
      SF DF DivP Seed b (by rw [show e+1+(e-1)+1=n from N,← Packet]; exact Wire) Peers
  obtain ⟨z₃,Run₃,Live₃,Read₃,Tail₃⟩ :=
    warmEntrySecond_livePrefix₃ hk Hk core (nextStart₂ k hk) t (afterC2 k hk,z) ⟨Run,Live⟩
  have Old (j : Fin (tapeCount k)) (H : 3*engineSpan k≤j.val) :
      z₃ (oldAddress (oldAddress j))=warmSquarePriorBoard₃ k on j :=
    (Read₃ _).trans (c2_frame_outside Frame _ (Or.inr H))
  have Aready (v : Bool) : z₃ (address₃ k 0 v)=(prepackedWordTape low.reverse high v).move .left := by
    rw [inputA_address]
    refine (Old _ ?_).trans (OldA v)
    cases v
    · change 3*engineSpan k≤3*engineSpan k+16
      omega
    · change 3*engineSpan k≤3*engineSpan k+17
      omega
  have FQready (v : Bool) : z₃ (address₃ k 1 v)=prepackedWordTape [] (rawCoefficients ys) v := by
    rw [inputFQ_address,fixedFRawCells]
    exact (Read₃ _).trans (by
      dsimp only [ys]
      rw [← N]
      exact FQ v)
  have Loan (j : Fin 8) (v : Bool) : z₃ (oldAddress (oldAddress (loanAtIndex k j v)))=
      prepackedWordTape [] (loans j) v := by
    have H := OldLoans j v
    cases v
    · change warmSquarePriorBoard₃ k on (loanAtIndex k j false)=_ at H
      exact (Old _ (by change 3*engineSpan k≤3*engineSpan k+(2*j.val+0); omega)).trans H
    · change warmSquarePriorBoard₃ k on (loanAtIndex k j true)=_ at H
      exact (Old _ (by change 3*engineSpan k≤3*engineSpan k+(2*j.val+1); omega)).trans H
  have SpentC2 : z₃ (oldAddress (oldAddress (engineAddress k 0 1)))=Tape.mk₂ spent.reverse [] := by
    refine (Read₃ _).trans ((c2_frame_outside Frame _ (Or.inl ?_)).trans Spent)
    have H : 0<engineSpan k := by unfold engineSpan; omega
    have B := Nat.mod_lt 1 H
    change 0*engineSpan k+1 % engineSpan k<2*engineSpan k
    omega
  have C2Frame : WarmSerialOldFrame₃ k core z₃ := by
    refine ⟨?_,?_,?_⟩
    · intro j v
      cases v
      · exact Old _ (by change 3*engineSpan k≤3*engineSpan k+(2*j.val+0); omega)
      · exact Old _ (by change 3*engineSpan k≤3*engineSpan k+(2*j.val+1); omega)
    · intro v
      refine (Read₃ _).trans (c2_frame_outside Frame _ (Or.inr ?_))
      cases v
      · change 3*engineSpan k≤3*engineSpan k+25
        omega
      · change 3*engineSpan k≤3*engineSpan k+26
        omega
    · intro v
      refine (Read₃ _).trans (c2_frame_outside Frame _ (Or.inr ?_))
      cases v
      · change 3*engineSpan k≤3*engineSpan k+23
        omega
      · change 3*engineSpan k≤3*engineSpan k+24
        omega
  let ruler := List.replicate m false
  have Wready (v : Bool) : z₃ (address₃ k 2 v)=prepackedWordTape [] ruler v := by
    rw [ruler_address]
    exact Loan 6 v
  have Pready (v : Bool) : z₃ (address₃ k 3 v)=prepackedWordTape []
      (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v := by
    rw [prime_address]
    exact Loan 2 v
  have Count (v : Bool) : z₃ (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape (List.replicate e true) [] v := by
    refine (Old _ ?_).trans (OldCount v)
    cases v
    · change 3*engineSpan k≤3*engineSpan k+20
      omega
    · change 3*engineSpan k≤3*engineSpan k+21
      omega
  have Virgin (j : Fin 7) (J : j=4 ∨ j=5 ∨ j=6) (v : Bool) : z₃ (address₃ k j v)=Tape.mk₁ [] := by
    have H : tapes k ≤ (address₃ k j v).val := by
      rcases J with rfl|rfl|rfl <;> cases v <;> exact Nat.le_add_right _ _
    exact (Tail₃ _ H).trans (Blank j J v)
  have XL : xs.length=n := by simp [xs,denseCoeffs]
  have YL : ys.length=n := by simp [ys,denseCoeffs]
  have Split : rawCoefficients xs=low++high :=
    (fixedFRawCells xs).trans (fixedMonic_packed_listing (R*R) m n (e+1))
  obtain ⟨rA,rZ,i,probe,BA,BZ,BI,ToProbe,Value,Packed,FQrow,CountOut,Scratch,KeepC0,ReturnFrame⟩ :=
    mountedWarmEntryAfterC2_probe₃ hk Hk e z₃ xs ys low high ruler (XL.trans YL.symm)
      (List.length_replicate) Split Aready FQready Wready Pready
      (Virgin 4 (Or.inl rfl)) (Virgin 5 (Or.inr (Or.inl rfl))) (Virgin 6 (Or.inr (Or.inr rfl))) Count
  have Residue : PrimeFieldFactorization.PublicFactorOutputCodec.ofDense zs=(R*R)%ₘ F :=
    (fixedMonic_return_of_dense e he R R F B U Q zs Degree Degree MonicF DegreeF
      High InverseB DQ Qread Value).2
  let d := (low.length+1+rA+1+rZ+1)+i+1
  let s : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (.inl (.inl (nextStart₂ k hk)),core)
  let u : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (.inl (.inl (afterC2 k hk)),z₃)
  let v : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) := (.inr .probe,probe)
  let done := warmResetBank z₃ (Tape.mk₂ (List.replicate (base+t) true) [])
  let out := warmResetBank probe (Tape.mk₂ (List.replicate (base+t+(d+1)) true) [])
  have Bank : warmResetBank core (Tape.mk₂ (List.replicate base true) [])=on := by
    funext l
    refine Fin.lastCases ?_ (fun j => ?_) l
    · simpa only [warmResetBank,Fin.lastCases_last] using Meter.symm
    · simp only [warmResetBank,Fin.lastCases_castSucc,core]
  have C2 := warmSquare_meteredSuffix₃ hk Hk base t s u ⟨Run₃,Live₃⟩
  change WarmSquareSerialLive M t
    (tag (.inl (.inl (nextStart₂ k hk))),warmResetBank core (Tape.mk₂ (List.replicate base true) []))
    (tag (.inl (.inl (afterC2 k hk))),done) at C2
  rw [Bank] at C2
  have Return := warmSquare_meteredSuffix₃ hk Hk (base+t) (d+1) u v ToProbe
  change WarmSquareSerialLive M (d+1) (tag (.inl (.inl (afterC2 k hk))),done) (tag (.inr .probe),out) at Return
  refine ⟨t,rA,rZ,i,done,out,?_,?_,?_,?_,C2,?_,Return,
    warmSquareSerial_join M (warmSquareSerial_join M Before C2) Return,?_,Residue,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [budget,payload,bits,ys]
    rw [← N]
    exact Cap
  · rwa [XL] at BA
  · rwa [YL] at BZ
  · rwa [XL] at BI
  · intro j
    simp only [done,warmResetBank,Fin.lastCases_castSucc]
    exact FQready j
  · simp only [out,d,warmResetBank,Fin.lastCases_last]
  · intro j
    simp only [out,warmResetBank,Fin.lastCases_castSucc]
    exact Packed j
  · intro j
    simp only [out,warmResetBank,Fin.lastCases_castSucc]
    exact FQrow j
  · intro j
    change out (oldAddress (oldAddress (highMarksAddress k j))).castSucc=_
    simp only [out,warmResetBank,Fin.lastCases_castSucc]
    exact CountOut j
  · intro j
    simp only [out,warmResetBank,Fin.lastCases_castSucc]
    exact Scratch j
  · change out (oldAddress (oldAddress (engineAddress k 0 1))).castSucc=_
    simp only [out,warmResetBank,Fin.lastCases_castSucc]
    exact KeepC0.trans SpentC2
  · refine ⟨?_,?_,?_⟩
    · intro j v
      simp only [out,warmResetBank,Fin.lastCases_castSucc]
      exact (ReturnFrame.loans j v).trans (C2Frame.loans j v)
    · intro v
      simp only [out,warmResetBank,Fin.lastCases_castSucc]
      exact (ReturnFrame.count v).trans (C2Frame.count v)
    · intro v
      simp only [out,warmResetBank,Fin.lastCases_castSucc]
      exact (ReturnFrame.divisor v).trans (C2Frame.divisor v)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Finish the physically admitted warm carry, keeping the meter and
    the real packed FQ. The unmetered carry delegate first halts here;
    the enclosing reset-capable machine is only at its live cut. -/
private theorem mountedWarmSquare_probeToReady₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (e : Nat) (R : Polynomial (ZMod p)) (zs ys : List (ZMod p))
    (Len : zs.length=2*e+1)
    (Value : PrimeFieldFactorization.PublicFactorOutputCodec.ofDense zs=R)
    (Degree : R.natDegree<e+1)
    (start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1))
    (paid base : Nat) (on : Fin (tapes₃ k+1) → Tape Bool) (spent : List Bool) :
    let M := warmSquareNextC0Machine₃ hk Hk
    let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
    let core : Fin (tapes₃ k) → Tape Bool := fun l => on l.castSucc
    let tag : Phase₃ k hk ⊕ WarmCarry₃ → WarmSquareSerialTag₃ k hk := fun q => .inl (.inl q)
    let rc := denseCoeffs R (e+1)
    WarmSquareSerialLive M paid start (tag (.inr .probe),on) →
    on (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate base true) [] →
    (∀ v, on (outputAddress₃ k v).castSucc=macPackedTape ⟨(paddedCoefficients zs).reverse,[]⟩ v) →
    (∀ v, on (address₃ k 5 v).castSucc=macPackedTape ⟨(paddedCoefficients ys).reverse,[]⟩ v) →
    (∀ v, warmSquarePriorBoard₃ k on (highMarksAddress k v)=prepackedWordTape (List.replicate e true) [] v) →
    (∀ v, on (address₃ k 6 v).castSucc=Tape.mk₁ []) →
    on (warmSerialC0Input₃ k)=Tape.mk₂ spent.reverse [] →
    ∃ (j : Nat) (out : Fin (tapes₃ k+1) → Tape Bool),
      j≤warmCarryClock₃ (rawWidth p) e ∧
      A.runToHalt j (.inr .probe,core)=some (j,(.inr .ready,fun l => out l.castSucc)) ∧
      WarmSquareSerialLive M j (tag (.inr .probe),on) (tag (.inr .ready),out) ∧
      WarmSquareSerialLive M (paid+j) start (tag (.inr .ready),out) ∧
      out (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate (base+j) true) [] ∧
      (∀ v, out (outputAddress₃ k v).castSucc=
        macPackedTape ⟨[],paddedCoefficients (rc++List.replicate e 0)⟩ v) ∧
      (∀ v, out (address₃ k 6 v).castSucc=prepackedWordTape [] (rawCoefficients rc) v) ∧
      (∀ v, warmSquarePriorBoard₃ k out (highMarksAddress k v)=prepackedWordTape [] (List.replicate e true) v) ∧
      (∀ v, out (address₃ k 5 v).castSucc=macPackedTape ⟨(paddedCoefficients ys).reverse,[]⟩ v) ∧
      out (warmSerialC0Input₃ k)=Tape.mk₂ spent.reverse [] ∧
      WarmSerialOldFrame₃ k (fun l => on l.castSucc) (fun l => out l.castSucc) := by
  intro M A core tag rc Before Meter Packed FQ Count Blank Spent
  obtain ⟨j,z,Cap,Halt,OutA,OutD,OutCount,OutFQ,Park⟩ :=
    mountedWarmCarry_paddedSubtracted₃ k e R zs ys core Len Value Degree Packed FQ Count Blank
  let C := warmCarry₃ k
  let I : WarmCarry₃ → Phase₃ k hk ⊕ WarmCarry₃ := Sum.inr
  obtain ⟨Run,Stop,Live⟩ := C.runToHalt_spec (.probe,core) (warmCarryClock₃ (rawWidth p) e)
    j (.ready,z) Halt
  have Project (u : FixedBitMultitape.Config WarmCarry₃ (tapes₃ k)) :
      A.step (I u.1,u.2)=(C.step u).map (fun t => (I t.1,t.2)) := by
    simp only [FixedBitMultitape.step,A,I,warmEntryMachine₃,Option.map_map]
    rfl
  have Step {s t : FixedBitMultitape.Config WarmCarry₃ (tapes₃ k)} (H : C.step s=some t) :
      A.step (I s.1,s.2)=some (I t.1,t.2) := by
    rw [Project, H, Option.map_some]
  have Native := warmSquareSerial_lift C A I (fun H => Step H) j (.probe,core) Live
  rw [Run] at Native
  have StopEntry : A.step (I .ready,z)=none := by
    rw [Project ((.ready,z) : FixedBitMultitape.Config WarmCarry₃ (tapes₃ k)),Stop,Option.map_none]
  have HaltEntry := warmSquareSerial_firstHalt A Native StopEntry
  let out := warmResetBank z (Tape.mk₂ (List.replicate (base+j) true) [])
  have Bank : warmResetBank core (Tape.mk₂ (List.replicate base true) [])=on := by
    funext l
    refine Fin.lastCases ?_ (fun u => ?_) l
    · simpa only [warmResetBank,Fin.lastCases_last] using Meter.symm
    · simp only [warmResetBank,Fin.lastCases_castSucc,core]
  have Tail := warmSquare_meteredSuffix₃ hk Hk base j (.inr .probe,core) (.inr .ready,z) Native
  change WarmSquareSerialLive M j
    (tag (.inr .probe),warmResetBank core (Tape.mk₂ (List.replicate base true) []))
    (tag (.inr .ready),out) at Tail
  rw [Bank] at Tail
  have Read (l : Fin (tapes₃ k)) : out l.castSucc=z l := by
    simp only [out,warmResetBank,Fin.lastCases_castSucc]
  refine ⟨j,out,Cap,?_,Tail,warmSquareSerial_join M Before Tail,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show (fun l : Fin (tapes₃ k) => out l.castSucc)=z from funext Read]
    exact HaltEntry
  · simp only [out,warmResetBank,Fin.lastCases_last]
  · intro l
    exact (Read _).trans (OutA l)
  · intro l
    exact (Read _).trans (OutD l)
  · intro l
    exact (Read (oldAddress (oldAddress (highMarksAddress k l)))).trans (OutCount l)
  · intro l
    exact (Read _).trans (OutFQ l)
  · change out (oldAddress (oldAddress (engineAddress k 0 1))).castSucc=_
    exact (Read _).trans ((Park _ (warmCarryKeepsC0Input₃ k)).trans Spent)
  · have H := warmCarrySerializerFrame₃ k Park
    exact ⟨fun i v => (Read _).trans (H.loans i v), fun v => (Read _).trans (H.count v),
      fun v => (Read _).trans (H.divisor v)⟩


/-- The only resident data the same fixed-F square needs at markerReady. -/
private abbrev WarmSquareMarkerRoundInv₃ {k p : Nat} [Fact p.Prime]
    (e a : Nat) (R F B : Polynomial (ZMod p))
    (marker : Fin (tapes₃ k+1) → Tape Bool) : Prop :=
  let pad := fun (G : Polynomial (ZMod p)) d =>
    (residentDenseCoefficients (rawWidth p) d G).flatten
  let loans := warmSerialOldLoans₃ p e a (pad B (e-1))
  let pay := warmSerialFixedFPayload₃ (k:=k) e a R none
  R.natDegree≤e ∧
  marker (warmSerialC0Input₃ k)=Tape.mk₁ (bootWire (List.ofFn pay)) ∧
  marker (Fin.last (tapes₃ k))=Tape.mk₁ [] ∧
  WarmSquareRelayOwners₃ k e loans (warmSquarePriorBoard₃ k marker) ∧
  WarmSquareFKeep₃ k e (pad F (e+1)) marker ∧
  ∀ l : Fin (tapes₃ k), warmResetDisposable₃ k l=true →
    l≠oldAddress (oldAddress (engineAddress k 0 1)) → marker l.castSucc=Tape.mk₁ []

private abbrev WarmSquareRoundReceipt₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (R F : Polynomial (ZMod p))
    (start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1))
    (old T : Nat) (marker ready final : Fin (tapes₃ k+1) → Tape Bool)
    (End : (Fin (tapes₃ k+1) → Tape Bool) → Prop → Prop) : Prop :=
  let pad := fun (G : Polynomial (ZMod p)) d =>
    (residentDenseCoefficients (rawWidth p) d G).flatten
  let R₂ := (R*R) %ₘ F
  let pay := warmSerialFixedFPayload₃ (k:=k) e a R none
  let L := 3*denseFieldSize pay+36
  let M := warmSquareNextC0Machine₃ hk Hk
  L≤T ∧
  WarmSquareSerialLive M old start (.inr .markerReady,marker) ∧
  WarmSquareSerialLive M T (.inr .markerReady,marker) (.inl (.inl (.inr .ready)),ready) ∧
  ready (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate T true) [] ∧
  ready (warmSerialC0Input₃ k)=Tape.mk₂ (bootWire (List.ofFn pay)).reverse [] ∧
  (warmResetMachine₃ hk Hk).runToHalt (3*T+4) (.inl (.inr .ready),ready) =
    some (3*T+4,(.inr .resetReady,final)) ∧
  WarmSquareSerialLive M (old+T+(3*T+4)) start (.inl (.inr .resetReady),final) ∧
  (∀ j, warmResetDisposable₃ k j=true → final j.castSucc=Tape.mk₁ []) ∧
  (∀ j, warmResetDisposable₃ k j=false → final j.castSucc=ready j.castSucc) ∧
  final (Fin.last (tapes₃ k))=Tape.mk₁ [] ∧
  (∀ v, final (address₃ k 6 v).castSucc=
    prepackedWordTape [] (rawCoefficients (denseCoeffs R₂ (e+1))) v) ∧
  (let pay₂ := warmSerialFixedFPayload₃ (k:=k) e a R₂ none
   let packet₂ := bootWire (List.ofFn pay₂)
   ∃ serialized : Fin (tapes₃ k+1) → Tape Bool,
     WarmSquareSerialLive M (warmSerialClock₃ pay₂) (.inl (.inr .resetReady),final)
       (.inr .serialized,serialized) ∧
     WarmSquareSerialLive M (old+T+(3*T+4)+warmSerialClock₃ pay₂) start (.inr .serialized,serialized) ∧
     serialized (warmSerialC0Input₃ k)=Tape.mk₁ packet₂ ∧
     serialized (warmSerialMark₃ k)=Tape.mk₁ (List.replicate packet₂.length true) ∧
     WarmSerialWords₃ k none serialized pay₂ ∧
     (∀ j, j≠warmSerialC0Input₃ k → j≠warmSerialMark₃ k → serialized j=final j) ∧
     (let cut := old+T+(3*T+4)+warmSerialClock₃ pay₂+(packet₂.length+1)
      ∃ marker₂ first : Fin (tapes₃ k+1) → Tape Bool,
        let tag := warmSquareNextC0AfterTag₃ k hk (marker₂ (warmSerialC0Input₃ k)).head
        End marker₂ (WarmSquareSerialLive M (packet₂.length+1) (.inr .serialized,serialized)
          (.inr .markerReady,marker₂) ∧
        WarmSquareSerialLive M cut start (.inr .markerReady,marker₂) ∧
        marker₂ (warmSerialC0Input₃ k)=Tape.mk₁ packet₂ ∧
        marker₂ (warmSerialMark₃ k)=Tape.mk₁ [] ∧
        (∀ v, marker₂ (warmSerialOperand₃ k v)=Tape.mk₁ []) ∧
        marker₂ (Fin.last (tapes₃ k))=Tape.mk₁ [] ∧
        (∀ j, j≠warmSerialC0Input₃ k → j≠warmSerialMark₃ k →
          (∀ v, j≠warmSerialOperand₃ k v) → marker₂ j=final j) ∧
        warmSquareLoaderView₃ hk marker₂=residentDenseLoadInitialAt k hk pay₂ ∧
        (∀ v, marker₂ (oldAddress (divisorAddress k v)).castSucc=
          prepackedWordTape [] (pad F (e+1)) v) ∧
        (warmResetMachine₃ hk Hk).step (warmSquareNextC0Start₃ k hk,marker₂)=some (tag,first) ∧
        M.step (.inr .markerReady,marker₂)=some (.inl tag,first) ∧
        WarmSquareSerialLive M (cut+1) start (.inl tag,first) ∧
        first (Fin.last (tapes₃ k))=Tape.mk₂ [true] [])))

private theorem warmSquare_modDegree₃ {p e : Nat} [Fact p.Prime]
    (F G : Polynomial (ZMod p)) (he : 0<e) (MonicF : F.Monic)
    (DegreeF : F.natDegree=e+1) : (G %ₘ F).natDegree<e+1 := by
  have Fne : F≠1 := by
    intro N
    rw [N,Polynomial.natDegree_one] at DegreeF
    omega
  rw [← DegreeF]
  exact Polynomial.natDegree_modByMonic_lt G MonicF Fne

private def warmSquareRoundCap₃ (k p e a : Nat) : Nat :=
  (12*residentDenseSourceCoefficientAt k+801)*
    (toomPointCount k)^(Nat.clog k (2*((2*e+1)*(rawWidth p+a))+1))

private abbrev warmSquareLiveClock {Q : Type} {N i : Nat} {M : FixedBitMultitape Q N}
    {s t : FixedBitMultitape.Config Q N} (_ : WarmSquareSerialLive M i s t) : Nat := i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The original admitted square, return, reset and serializer, shared
    by the cold compatibility projection and a local live marker round. -/
private theorem mountedWarmSquare_roundFromAdmitted₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (R F B : Polynomial (ZMod p))
    (DR : R.natDegree≤e) (MonicF : F.Monic) (DegreeF : F.natDegree=e+1)
    (DB : B.natDegree≤e-1)
    (InverseB : (Polynomial.X^e : Polynomial (ZMod p)) ∣ F.reflect (e+1)*B-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1))
    (old : Nat) (marker : Fin (tapes₃ k+1) → Tape Bool)
    (Admitted : WarmSquareC0Admitted₃ hk Hk start old marker)
    (Load : let pay := warmSerialFixedFPayload₃ (k:=k) e a R none
            WarmSquareSerialLive (residentDenseSource k hk Hk) (3*denseFieldSize pay+36)
              (warmSquareLoaderView₃ hk marker) (residentDenseLoadReadyAt k hk pay))
    (Owners : WarmSquareRelayOwners₃ k e
      (warmSerialOldLoans₃ p e a (residentDenseCoefficients (rawWidth p) (e-1) B).flatten)
      (warmSquarePriorBoard₃ k marker))
    (FKeep : WarmSquareFKeep₃ k e
      (residentDenseCoefficients (rawWidth p) (e+1) F).flatten marker)
    (Virgin : ∀ l : Fin (tapes₃ k), warmResetDisposable₃ k l=true →
      l≠oldAddress (oldAddress (engineAddress k 0 1)) → marker l.castSucc=Tape.mk₁ []) :
    ∃ (T : Nat) (ready final : Fin (tapes₃ k+1) → Tape Bool),
      (let pay₂ := warmSerialFixedFPayload₃ (k:=k) e a ((R*R) %ₘ F) none
       T+(3*T+4)+(warmSerialClock₃ pay₂+((bootWire (List.ofFn pay₂)).length+1))≤
         warmSquareRoundCap₃ k p e a) ∧
      WarmSquareRoundReceipt₃ hk Hk e a R F start old T marker ready final
        (fun next End => End ∧ WarmSquareMarkerRoundInv₃ e a ((R*R) %ₘ F) F B next) := by
  let m := rawWidth p
  let w := m+a
  let n := 2*e+1
  let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
  let loans := warmSerialOldLoans₃ p e a (pad B (e-1))
  let R₂ := (R*R) %ₘ F
  let pay := warmSerialFixedFPayload₃ (k:=k) e a R none
  let L := 3*denseFieldSize pay+36
  let M := warmSquareNextC0Machine₃ hk Hk
  let O := warmSquareSerialMachine₃ hk Hk
  have Marker : WarmSquareSerialLive M old start (.inr .markerReady,marker) := by
    obtain ⟨At,_,_,_,First⟩ := Admitted
    exact ⟨At,fun j J => First.2 j (J.trans (Nat.lt_succ_self _))⟩
  have Rlt (G : Polynomial (ZMod p)) : (G %ₘ F).natDegree<e+1 :=
    warmSquare_modDegree₃ F G he MonicF DegreeF
  have C1 := mountedWarmSquare_nextC1Product₃ hk Hk e a R B he ha DR DB Safe start old
    marker (pad F (e+1)) FKeep Owners Admitted Load
  have N : e+e+1=2*e+1 := by omega
  simp only [N] at C1
  obtain ⟨i₀,j₀,r₁,t₁,issued,c1,PackCap,C0Cap,Relay1Cap,C1Cap,_,C1live,C1meter,Answer,Issued,FNext,C1frame⟩ := C1
  let xs := denseCoeffs (R*R) n
  let enc := fun c : ZMod p => canonicalBits m c.val
  let low := ((xs.take (e+1)).map enc).flatten
  let blocks := (xs.drop (e+1)).reverse.map enc
  let hi := (blocks.flatMap List.reverse).reverse
  let U := PrimeFieldFactorization.PublicFactorOutputCodec.ofDense ((xs.drop (e+1)).reverse)
  let P := U*B
  let packet₁ := bootWire (blocks.flatten::List.ofFn loans)
  let spent := bootWire (List.ofFn pay)
  obtain ⟨i₂,next,DecodeCap,C2Tail,C2in,C2meter,C2wire,C2peers,_,A,Count,OldLoans,C2F,Long,Blank,Spent⟩ :=
    mountedWarmSquare_c1ToC2₃ hk Hk e he P start (old+L+i₀+j₀+r₁+t₁) (L+i₀+j₀+r₁+t₁)
      issued c1 loans (pad F (e+1)) packet₁ low hi spent rfl Issued FNext C1frame C1meter
      C1live Answer
  obtain ⟨t₂,rA,rZ,i,_,probe,C2Cap,FrameA,FrameZ,SubCap,_,_,_,ToProbe,ProbeMeter,Value,Product,FQ,Counts,Scratch,Input,ProbeFrame⟩ :=
    mountedWarmSquare_c2ToProbe₃ hk Hk e a he ha R F B DR MonicF DegreeF InverseB Safe
      start _ _ next spent C2in C2meter C2wire C2peers A Count OldLoans Blank Spent
  let Q := PrimeFieldFactorization.PublicFactorOutputCodec.ofDense (((denseCoeffs P (2*e-1)).take e).reverse)
  let ys := denseCoeffs (F*Q) n
  let zs := xs.zipWith (· - ·) ys
  have ZL : zs.length=2*e+1 := by simp [zs,xs,ys,n,denseCoeffs]
  obtain ⟨j,ready,CarryCap,_,_,All,ReadyMeter,_,Raw,HighOut,_,ReadyInput,CarryFrame⟩ :=
    mountedWarmSquare_probeToReady₃ hk Hk e R₂ zs ys ZL Value (Rlt (R*R))
      start _ _ probe spent ToProbe ProbeMeter Product FQ Counts Scratch Input
  let t₀ := L+i₀+j₀
  let r₂ := warmSquareLiveClock (M:=M) C2Tail
  let prior := t₀+r₁+t₁+r₂+t₂
  let d := (low.length+1+rA+1+rZ+1)+i+1
  let T := prior+(d+1)+j
  have Loaded : L≤T := by
    dsimp only [T,prior,t₀]
    omega
  have Meter : ready (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate T true) [] := ReadyMeter
  have Done : WarmSquareSerialLive M (old+T) start (.inl (.inl (.inr .ready)),ready) := by
    change WarmSquareSerialLive M (old+L+i₀+j₀+r₁+t₁+r₂+t₂+(d+1)+j)
      start (.inl (.inl (.inr .ready)),ready) at All
    simpa only [T,prior,t₀,Nat.add_assoc] using All
  let packedN := n*w
  let G := (toomPointCount k)^(Nat.clog k (2*packedN+1))
  let C := residentDenseSourceCoefficientAt k
  have XL : xs.length=n := by simp [xs,denseCoeffs]
  have RawA : packFixedBlocks (Nat.clog 2 p) ((denseCoeffs (R*R) (2*e+1)).map ZMod.val)=low++hi :=
    fixedMonic_packed_listing (R*R) m n (e+1)
  have HA : blocks.length=e := by
    simp only [blocks,List.length_map,List.length_reverse,List.length_drop,XL,n]
    omega
  have EP : e≤2*e-1 := by omega
  have HP : (((denseCoeffs P (2*e-1)).take e).map enc).length=e := by
    simp only [List.length_map,List.length_take,denseCoeffs,List.length_range,Nat.min_eq_left EP]
  have Len₁ : (loans 6).length=m := by
    change (List.replicate m false).length=m
    exact List.length_replicate
  have Len₂ : (fixedFSecondLoans loans (pad F (e+1)) n 6).length=m := Len₁
  have Loans₂ : fixedFSecondLoans loans (pad F (e+1)) (2*e+1)=
      (![(residentDenseCoefficients (Nat.clog 2 p) (e+1) F).flatten,
        canonicalBits (Nat.clog 2 p+a) (2^(Nat.clog 2 p+a)/p),canonicalBits (Nat.clog 2 p+1) p,
        List.replicate (Nat.clog 2 p+a) false,List.replicate (2*e+1) true,
        List.replicate (Nat.clog 2 p) false,List.replicate (Nat.clog 2 p) false,
        List.replicate a false] : Fin 8 → List Bool) := by
    funext l
    fin_cases l <;> rfl
  have N₁ : e-1+(e-1)+1=2*e-1 := by omega
  have N₂ : e+1+(e-1)+1=2*e+1 := by omega
  have Prefix : 6≤packedN ∧ packedN≤G ∧ prior≤3*(C*G)+149*packedN+115 := by
    refine fixedFPaidPrefixClock Hk e a he ha R R F B t₀ r₁ t₁ r₂ t₂ ?_ ?_ ?_ ?_ ?_
    · rw [RawA]
      simp only [threeProductCap,N,canonicalBits_length]
      let Pack0 := residentDensePackingBudget m a (e+1) (e+1)+1
      let Core0 := residentOperandBudgetAt k (w*(e+1)) (w*(e+1)) w (m+1) w n m
      let Drain0 := 4*(low++hi).length+6
      change L+i₀+j₀≤L+(Pack0+Core0)+Drain0
      have P₀ : i₀≤Pack0 := PackCap
      have M₀ : j₀≤Core0+Drain0 := C0Cap
      simpa only [Pack0,Core0,Drain0,Nat.add_assoc] using
        Nat.add_le_add (Nat.add_le_add_left P₀ L) M₀
    · rw [RawA]
      change r₁≤prepackedFieldTicks (low++hi)+2+
        (((low++hi).length+1+(3*m+4)*e+
          (2+listedFieldTicks loans (List.finRange 8))+(packet₁.length+2))+1)
      change r₁≤prepackedFieldTicks (low++hi)+2+
        (((low++hi).length+1+(3*(loans 6).length+4)*blocks.length+
          (2+listedFieldTicks loans (List.finRange 8))+(packet₁.length+2))+1) at Relay1Cap
      rwa [Len₁,HA] at Relay1Cap
    · simpa only [threeProductCap,N₁,rawWidth] using C1Cap
    · rw [← Loans₂]
      let bs := ((denseCoeffs P (2*e-1)).take e).map enc
      let ls := fixedFSecondLoans loans (pad F (e+1)) n
      let wire := bootWire (ls 0::bs.reverse.flatten::secondSuffix.map ls)
      let dec := prepackedFieldTicks (packFixedBlocks m ((denseCoeffs P (2*e-1)).map ZMod.val))
      change (((2*packet₁.length+4)+(i₂+1))+(bs.length*(2*(ls 6).length+3)+2))+
        ((3*(ls 0).length+3)+(3*(ls 6).length+4)*bs.reverse.length+(2+listedFieldTicks ls secondSuffix))+
        (wire.length+2+1) ≤
        (((2*packet₁.length+4)+(dec+1))+(e*(2*m+3)+2))+
        ((3*(ls 0).length+3)+(3*m+4)*e+(2+listedFieldTicks ls secondSuffix))+(wire.length+2+1)
      have BS : bs.length=e := HP
      have BR : bs.reverse.length=e := by rw [List.length_reverse,BS]
      have Width : (ls 6).length=m := Len₂
      rw [BR,BS,Width]
      have Dec : i₂≤dec := DecodeCap
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.add_le_add_right Dec 1) _) _) _) _
    · simpa only [threeProductCap,N₂,rawWidth] using C2Cap
  obtain ⟨N6,NG,PriorBound⟩ := Prefix
  have ReadyBound : T≤(3*C+191)*G := by
    rw [show T=(prior+d)+1+j by simp only [T,Nat.add_assoc]]
    exact fixedFWarmReadyClock (k:=k) e a he ha xs prior rA rZ i j XL N6 NG PriorBound
      FrameA FrameZ SubCap CarryCap
  have Local : WarmSquareSerialLive M T (.inr .markerReady,marker)
      (.inl (.inl (.inr .ready)),ready) := by
    refine ⟨?_,?_⟩
    · have E := Done.1
      rwa [FixedBitMultitape.run_add,Marker.1] at E
    · intro j J
      have E := Done.2 (old+j) (by omega)
      rwa [FixedBitMultitape.run_add,Marker.1] at E
  let Nₘ := warmResetMachine₃ hk Hk
  let final := warmResetBank
    (fun j => if warmResetDisposable₃ k j then Tape.mk₁ [] else ready j.castSucc)
    (Tape.mk₁ [])
  obtain ⟨Reset,Clear,Keep,Untick⟩ :=
    mountedWarmReset_fromWarmReady₃ hk Hk M marker ready T pay Local.1 Meter ReadyInput Loaded Virgin
  obtain ⟨End,_,Live⟩ := Nₘ.runToHalt_spec (.inl (.inr .ready),ready) (3*T+4)
    (3*T+4) (.inr .resetReady,final) Reset
  have Last := warmSquareSerial_lift Nₘ M Sum.inl
    (fun E => warmSquareNextC0_nativeStep₃ hk Hk E) (3*T+4) (.inl (.inr .ready),ready) Live
  rw [End] at Last
  have FinalRaw (v : Bool) : final (warmSerialOperand₃ k v)=
      prepackedWordTape [] (rawCoefficients (denseCoeffs R₂ (e+1))) v :=
    (Keep _ (warmReset_keepsCarry₃ k v)).trans (Raw v)
  have AtNext (i : Fin 8) (v : Bool) :
      next (oldAddress (oldAddress (loanAtIndex k i v))).castSucc=prepackedWordTape [] (loans i) v := by
    have H := OldLoans i v
    cases v
    · change next (oldAddress (oldAddress (loanAtIndex k i false))).castSucc = _ at H
      exact H
    · change next (oldAddress (oldAddress (loanAtIndex k i true))).castSucc = _ at H
      exact H
  have FinalLoan (i : Fin 8) (v : Bool) :
      final (oldAddress (oldAddress (loanAtIndex k i v))).castSucc=prepackedWordTape [] (loans i) v :=
    (Keep _ (warmReset_keepsLoans₃ k i v)).trans <|
      (CarryFrame.loans i v).trans <| (ProbeFrame.loans i v).trans (AtNext i v)
  have FinalLoans : originalLoanHeads k loans (warmSquarePriorBoard₃ k final) := by
    intro i v
    cases v
    · change final (oldAddress (oldAddress (loanAtIndex k i false))).castSucc = _
      exact FinalLoan i false
    · change final (oldAddress (oldAddress (loanAtIndex k i true))).castSucc = _
      exact FinalLoan i true
  have FinalCount (v : Bool) :
      final (warmSerialCount₃ k v)=prepackedWordTape [] (List.replicate (2*e+1) true) v :=
    (Keep _ (warmReset_keepsSecondInputs₃ k v).2).trans <|
      (CarryFrame.count v).trans <| (ProbeFrame.count v).trans (Long v)
  have FinalF (v : Bool) : final (oldAddress (divisorAddress k v)).castSucc=
      prepackedWordTape [] (pad F (e+1)) v :=
    (Keep _ (warmReset_keepsSecondInputs₃ k v).1).trans <|
      (CarryFrame.divisor v).trans <| (ProbeFrame.divisor v).trans (C2F v)
  let pay₂ := warmSerialFixedFPayload₃ (k:=k) e a R₂ none
  have Heads : WarmSerialWords₃ k none final pay₂ :=
    warmSerialFixedFWords₃ e a R₂ none final (pad B (e-1)) FinalRaw
      (by intro _ _ H; cases H) FinalLoans FinalCount
  have WireBlank : final (warmSerialC0Input₃ k)=Tape.mk₁ [] := by
    apply Clear (oldAddress (oldAddress (engineAddress k 0 1)))
    unfold warmResetDisposable₃
    apply decide_eq_true
    left
    have H := (1 : Fin (engineSpan k)).isLt
    change 1 < engineSpan k at H
    change 0*engineSpan k+1 < 3*engineSpan k
    omega
  have MarkBlank : final (warmSerialMark₃ k)=Tape.mk₁ [] := by
    apply Clear (oldAddress (oldAddress (wireMarksAddress k)))
    unfold warmResetDisposable₃
    apply decide_eq_true
    exact Or.inr (Or.inr (Or.inl rfl))
  obtain ⟨serialized,Write,Wire₂,Mark₂,Heads₂,Frame₂⟩ :=
    mountedWarmSerial₃ k none final pay₂ Heads WireBlank MarkBlank
  have Pos : 0 < warmSerialClock₃ pay₂ := by unfold warmSerialClock₃; omega
  have Send := warmSquareSerial_resetReadyLive₃ hk Hk (warmSerialClock₃ pay₂)
    .serialized final serialized Pos Write
  let src : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1) :=
    (.inl (.inr .resetReady),final)
  have Live := warmSquareSerial_lift O M id
    (fun E => warmSquareNextC0_livePrefixStep₃ hk Hk E) (warmSerialClock₃ pay₂) src Send.2
  rw [Send.1] at Live
  change WarmSquareSerialLive M (warmSerialClock₃ pay₂) src (.inr .serialized,serialized) at Live
  have ResetLive := warmSquareSerial_join M Done Last
  have FieldLen : (pad R₂ e).length=m*(e+1) := by
    change (residentDenseCoefficients m e R₂).flatten.length=m*(e+1)
    simpa only [residentDenseCoefficients,packFixedBlocks,List.flatMap_def,List.length_map,
      denseCoeffs,List.length_range] using
      packFixedBlocksLength m ((denseCoeffs R₂ (e+1)).map ZMod.val)
  have Size : denseFieldSize pay₂=m*n+6*m+3*a+n+1 := by
    change ([(pad R₂ e).length,(pad R₂ e).length,(canonicalBits w (2^w/p)).length,
      (canonicalBits (m+1) p).length,(List.replicate w false).length,
      (List.replicate n true).length,(List.replicate m false).length,
      (List.replicate m false).length,(List.replicate a false).length] : List Nat).sum=_
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero,FieldLen,canonicalBits_length,List.length_replicate]
    dsimp only [w,n]
    ring
  have WidthPos : 0<m := Nat.clog_pos (by decide) (Fact.out : Nat.Prime p).one_lt
  have W2 : 2≤w := by dsimp only [w]; omega
  have MN : m*n≤packedN := by
    rw [Nat.mul_comm m n]
    exact Nat.mul_le_mul_left n (Nat.le_add_right _ _)
  have WN : 6*w≤2*packedN := by
    calc
      _ = 2*(3*w) := by ring
      _ ≤ 2*packedN := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (by dsimp only [n]; omega))
  have nN : n+1≤packedN := by
    have H := Nat.mul_le_mul_left n W2
    change n*2≤packedN at H
    have K : 1≤n := by dsimp only [n]; omega
    omega
  have DBound : denseFieldSize pay₂≤4*packedN := by
    rw [Size]
    have W : w=m+a := rfl
    omega
  have Uniform : T+(3*T+4)+(warmSerialClock₃ pay₂+((bootWire (List.ofFn pay₂)).length+1))≤
      warmSquareRoundCap₃ k p e a := by
    rw [denseFieldWireLength,warmSerialClock₃]
    calc
      _ ≤ 4*((3*C+191)*G)+28*packedN+52 := by omega
      _ ≤ 4*((3*C+191)*G)+37*G := by omega
      _ = (12*C+801)*G := by ring
  refine ⟨T,ready,final,Uniform,Loaded,Marker,Local,Meter,ReadyInput,Reset,
    ResetLive,Clear,Keep,Untick,FinalRaw,?_⟩
  have SerializedLive := warmSquareSerial_join M ResetLive Live
  let packet₂ := bootWire (List.ofFn pay₂)
  let S := warmSerialMachine₃ k none
  have Fit : (pay₂ 0).length≤packet₂.length :=
    warmSerial_fieldFits (pay₂ 0) (List.ofFn pay₂) (List.mem_ofFn.mpr ⟨0,rfl⟩)
  obtain ⟨marker₂,Retired,WireAt,MarkAt,RawAt,_,RetireFrame⟩ :=
    mountedWarmSerialRetire₃ k S .serialized .markerReady (fun _ => rfl)
      (pay₂ 0) packet₂ serialized Fit Wire₂ Mark₂ (Heads₂ 0)
  have NativeRetire : WarmSquareSerialLive S (packet₂.length+1)
      (.serialized,serialized) (.markerReady,marker₂) := Retired
  have Retire := warmSquareSerial_lift S M Sum.inr
    (fun E => warmSquareNextC0_livePrefixStep₃ hk Hk (warmSquareSerial_rightStep₃ hk Hk E))
    (packet₂.length+1) (.serialized,serialized) NativeRetire.2
  rw [NativeRetire.1] at Retire
  change WarmSquareSerialLive M (packet₂.length+1)
    (.inr .serialized,serialized) (.inr .markerReady,marker₂) at Retire
  have AtMarker₂ := warmSquareSerial_join M SerializedLive Retire
  change (∀ q, q≠warmSerialMark₃ k → (∀ v, q≠warmSerialOperand₃ k v) →
    marker₂ q=serialized q) at RetireFrame
  have Park (q : Fin (tapes₃ k+1)) (JW : q≠warmSerialC0Input₃ k)
      (JM : q≠warmSerialMark₃ k) (JR : ∀ v, q≠warmSerialOperand₃ k v) :
      marker₂ q=final q :=
    (RetireFrame q JM JR).trans (Frame₂ q JW JM)
  let mtr := Fin.last (tapes₃ k)
  have Apart (j : Fin (tapes₃ k)) : mtr≠j.castSucc := by
    intro E
    have H := congrArg (fun q : Fin (tapes₃ k+1) => q.val) E
    change tapes₃ k=j.val at H
    exact (Nat.ne_of_lt j.isLt) H.symm
  have Fresh : marker₂ mtr=Tape.mk₁ [] :=
    (Park _ (Apart _) (Apart _) (fun v => Apart (address₃ k 6 v))).trans Untick
  have Initial := warmSquareLoaderView_initial₃ hk marker₂ pay₂ WireAt
    (warmSquareEngineZeroVirgin₃ k final marker₂ Clear Park)
  have HighRead (v : Bool) : warmSquarePriorBoard₃ k final (highMarksAddress k v)=
      prepackedWordTape [] (List.replicate e true) v :=
    (Keep _ (warmReset_keepsHighCount₃ k v)).trans (HighOut v)
  obtain ⟨Owners₂,FKeep₂,Virgin₂⟩ :=
    warmSquare_markerOwners₃ k e loans (pad F (e+1)) final marker₂ Clear Park MarkAt RawAt
      HighRead FinalLoans FinalF FinalCount
  have Owned₂ : WarmSquareMarkerRoundInv₃ e a R₂ F B marker₂ :=
    ⟨Nat.le_of_lt_succ (Rlt (R*R)),WireAt,Fresh,Owners₂,FKeep₂,Virgin₂⟩
  obtain ⟨first,Native,Gate,NextAdmitted,NextMeter⟩ :=
    mountedWarmSquare_liveC0Row₃ hk Hk start _ marker₂ AtMarker₂ Fresh
  exact ⟨serialized,Live,SerializedLive,Wire₂,Mark₂,Heads₂,Frame₂,marker₂,first,
    ⟨Retire,AtMarker₂,WireAt,MarkAt,RawAt,Fresh,Park,Initial,FKeep₂.divisor,
      Native,Gate,NextAdmitted,NextMeter⟩,Owned₂⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- One complete continuing square on the actual warmed inlet. Start
    at the original fixed-F witness, retain its attained marker cut,
    then reset, serialize, retire and take the native C0 tag row once. -/
private theorem mountedWarmSquare_nextResetReady₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (x y F B : Polynomial (ZMod p))
    (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (MonicF : F.Monic) (DegreeF : F.natDegree=e+1) (DB : B.natDegree≤e-1)
    (InverseB : (Polynomial.X^e : Polynomial (ZMod p)) ∣ F.reflect (e+1)*B-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (s : Fin (tapes k) → Tape Bool) :
    let m := rawWidth p
    let w := m+a
    let n := 2*e+1
    let pad := fun (f : Polynomial (ZMod p)) d => (residentDenseCoefficients m d f).flatten
    let pay₀ := denseFieldPayload (pad x e) (pad y e)
      (canonicalBits w (2^w/p)) (canonicalBits (m+1) p) (List.replicate w false)
      (List.replicate n true) (List.replicate m false)
      (List.replicate m false) (List.replicate a false)
    let loans := warmSerialOldLoans₃ p e a (pad B (e-1))
    let b₀ := fun i : Fin (tapeCount k) => s (oldAddress i)
    b₀ (engineAddress k 0 1)=Tape.mk₁ (bootWire (List.ofFn pay₀)) →
    (∀ i : Fin (engineSpan k), i≠1 → b₀ (engineAddress k 0 i)=Tape.mk₁ []) →
    (∀ (r : Fin 3), r≠0 → ∀ i : Fin (engineSpan k), b₀ (engineAddress k r i)=Tape.mk₁ []) →
    originalLoanHeads k loans b₀ →
    (∀ v, b₀ (dividendAddress k v)=prepackedWordTape [] [] v) →
    (∀ v, b₀ (temporaryAddress k v)=prepackedWordTape [] [] v) →
    b₀ (wireMarksAddress k)=Tape.mk₁ [] →
    (∀ v, b₀ (highMarksAddress k v)=prepackedWordTape [] (List.replicate e true) v) →
    (∀ v, s (divisorAddress k v)=prepackedWordTape [] (pad F (e+1)) v) →
    (∀ v, s (c2CountAddress k v)=prepackedWordTape [] (List.replicate n true) v) →
    (∀ v, s (quotientAddress k v)=prepackedWordTape [] [] v) →
    let R := (x*y) %ₘ F
    let R₂ := (R*R) %ₘ F
    let pay := warmSerialFixedFPayload₃ (k:=k) e a R none
    let L := 3*denseFieldSize pay+36
    let M := warmSquareNextC0Machine₃ hk Hk
    let start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1) :=
      (.inl (warmResetStart₃ hk s).1,(warmResetStart₃ hk s).2)
    ∃ (old T : Nat) (marker ready final : Fin (tapes₃ k+1) → Tape Bool),
      L≤T ∧
      WarmSquareSerialLive M old start (.inr .markerReady,marker) ∧
      WarmSquareSerialLive M T (.inr .markerReady,marker) (.inl (.inl (.inr .ready)),ready) ∧
      ready (Fin.last (tapes₃ k))=Tape.mk₂ (List.replicate T true) [] ∧
      ready (warmSerialC0Input₃ k)=Tape.mk₂ (bootWire (List.ofFn pay)).reverse [] ∧
      (warmResetMachine₃ hk Hk).runToHalt (3*T+4) (.inl (.inr .ready),ready) =
        some (3*T+4,(.inr .resetReady,final)) ∧
      WarmSquareSerialLive M (old+T+(3*T+4)) start (.inl (.inr .resetReady),final) ∧
      (∀ j, warmResetDisposable₃ k j=true → final j.castSucc=Tape.mk₁ []) ∧
      (∀ j, warmResetDisposable₃ k j=false → final j.castSucc=ready j.castSucc) ∧
      final (Fin.last (tapes₃ k))=Tape.mk₁ [] ∧
      (∀ v, final (address₃ k 6 v).castSucc=
        prepackedWordTape [] (rawCoefficients (denseCoeffs R₂ (e+1))) v) ∧
      (let pay₂ := warmSerialFixedFPayload₃ (k:=k) e a R₂ none
       let packet₂ := bootWire (List.ofFn pay₂)
       ∃ serialized : Fin (tapes₃ k+1) → Tape Bool,
         WarmSquareSerialLive M (warmSerialClock₃ pay₂) (.inl (.inr .resetReady),final)
           (.inr .serialized,serialized) ∧
         WarmSquareSerialLive M (old+T+(3*T+4)+warmSerialClock₃ pay₂) start (.inr .serialized,serialized) ∧
         serialized (warmSerialC0Input₃ k)=Tape.mk₁ packet₂ ∧
         serialized (warmSerialMark₃ k)=Tape.mk₁ (List.replicate packet₂.length true) ∧
         WarmSerialWords₃ k none serialized pay₂ ∧
         (∀ j, j≠warmSerialC0Input₃ k → j≠warmSerialMark₃ k → serialized j=final j) ∧
         (let cut := old+T+(3*T+4)+warmSerialClock₃ pay₂+(packet₂.length+1)
          ∃ marker₂ first : Fin (tapes₃ k+1) → Tape Bool,
            let tag := warmSquareNextC0AfterTag₃ k hk (marker₂ (warmSerialC0Input₃ k)).head
            WarmSquareSerialLive M (packet₂.length+1) (.inr .serialized,serialized)
              (.inr .markerReady,marker₂) ∧
            WarmSquareSerialLive M cut start (.inr .markerReady,marker₂) ∧
            marker₂ (warmSerialC0Input₃ k)=Tape.mk₁ packet₂ ∧
            marker₂ (warmSerialMark₃ k)=Tape.mk₁ [] ∧
            (∀ v, marker₂ (warmSerialOperand₃ k v)=Tape.mk₁ []) ∧
            marker₂ (Fin.last (tapes₃ k))=Tape.mk₁ [] ∧
            (∀ j, j≠warmSerialC0Input₃ k → j≠warmSerialMark₃ k →
              (∀ v, j≠warmSerialOperand₃ k v) → marker₂ j=final j) ∧
            warmSquareLoaderView₃ hk marker₂=residentDenseLoadInitialAt k hk pay₂ ∧
            (∀ v, marker₂ (oldAddress (divisorAddress k v)).castSucc=
              prepackedWordTape [] (pad F (e+1)) v) ∧
            (warmResetMachine₃ hk Hk).step (warmSquareNextC0Start₃ k hk,marker₂)=some (tag,first) ∧
            M.step (.inr .markerReady,marker₂)=some (.inl tag,first) ∧
            WarmSquareSerialLive M (cut+1) start (.inl tag,first) ∧
            first (Fin.last (tapes₃ k))=Tape.mk₂ [true] [])) := by
  intro m w n pad pay₀ loans b₀ Wire0 Work0 Peers Loans StartA Tmp Mark High Ftail CountTail QTail
    R R₂ pay L M start
  let SClock := warmSerialClock₃ pay+((bootWire (List.ofFn pay)).length+1)
  obtain ⟨prior,oldReset,marker,_,_,Paid,Wire,_,_,Tick,Frame,_,Load,Owners,FKeep,Virgin⟩ :=
    mountedWarmSquareSerial_fixedFWithOwners₃ hk Hk e a he ha x y F B
      DX DY MonicF DegreeF DB InverseB Safe s
      Wire0 Work0 Peers Loans StartA Tmp Mark High Ftail CountTail QTail
  let old := prior+(3*prior+4)+SClock
  have DR : R.natDegree≤e :=
    Nat.le_of_lt_succ (warmSquare_modDegree₃ F (x*y) he MonicF DegreeF)
  obtain ⟨first₀,Native₀,_,At₀,_,Live₀,Fresh₀,_⟩ :=
    mountedWarmSquare_nextC0Row₃ hk Hk start old oldReset marker (bootWire (List.ofFn pay))
      Paid Wire Tick Frame
  have Admitted₀ : WarmSquareC0Admitted₃ hk Hk start old marker := by
    let q := warmSquareNextC0AfterTag₃ k hk (marker (warmSerialC0Input₃ k)).head
    exact ⟨At₀,Fresh₀,(q,first₀),Native₀,Live₀⟩
  obtain ⟨T,ready,final,_,Loaded,Marker,Local,Meter,ReadyInput,Reset,ResetLive,Clear,Keep,Untick,
    FinalRaw,serialized,Live,SerializedLive,Wire₂,Mark₂,Heads₂,Frame₂,marker₂,first,Tail,_⟩ :=
    mountedWarmSquare_roundFromAdmitted₃ hk Hk e a he ha R F B DR MonicF DegreeF DB InverseB
      Safe start old marker Admitted₀ Load Owners FKeep Virgin
  exact ⟨old,T,marker,ready,final,Loaded,Marker,Local,Meter,ReadyInput,Reset,ResetLive,Clear,Keep,
    Untick,FinalRaw,serialized,Live,SerializedLive,Wire₂,Mark₂,Heads₂,Frame₂,marker₂,first,Tail⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- One complete R,R round on a literal live marker. Its next loader
    tag row belongs to the next round, not this clock. -/
private theorem mountedWarmSquare_roundClock₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (R F B : Polynomial (ZMod p))
    (MonicF : F.Monic) (DegreeF : F.natDegree=e+1) (DB : B.natDegree≤e-1)
    (InverseB : (Polynomial.X^e : Polynomial (ZMod p)) ∣ F.reflect (e+1)*B-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (marker : Fin (tapes₃ k+1) → Tape Bool)
    (Owned : WarmSquareMarkerRoundInv₃ e a R F B marker) :
    let M := warmSquareNextC0Machine₃ hk Hk
    let pay := warmSerialFixedFPayload₃ (k:=k) e a R none
    let R' := (R*R) %ₘ F
    let pay' := warmSerialFixedFPayload₃ (k:=k) e a R' none
    let packet' := bootWire (List.ofFn pay')
    let SClock := warmSerialClock₃ pay'+(packet'.length+1)
    ∃ (T : Nat) (next : Fin (tapes₃ k+1) → Tape Bool),
      3*denseFieldSize pay+36≤T ∧
      WarmSquareSerialLive M (T+(3*T+4)+SClock)
        (.inr .markerReady,marker) (.inr .markerReady,next) ∧
      WarmSquareMarkerRoundInv₃ e a R' F B next ∧
      T+(3*T+4)+SClock≤warmSquareRoundCap₃ k p e a := by
  intro M pay R' pay' packet' SClock
  obtain ⟨DR,Wire,Fresh,Owners,FKeep,Virgin⟩ := Owned
  let start : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1) :=
    (.inr .markerReady,marker)
  have Here : WarmSquareSerialLive M 0 start (.inr .markerReady,marker) :=
    ⟨rfl,fun _ J => (Nat.not_lt_zero _ J).elim⟩
  obtain ⟨first,Native,_,One,_⟩ := mountedWarmSquare_liveC0Row₃ hk Hk start 0 marker Here Fresh
  have Admit : WarmSquareC0Admitted₃ hk Hk start 0 marker := by
    let q := warmSquareNextC0AfterTag₃ k hk (marker (warmSerialC0Input₃ k)).head
    exact ⟨Here.1,Fresh,(q,first),Native,One⟩
  have Blank (i : Fin (engineSpan k)) (I : i≠1) :
      marker (warmSquareEngineZeroAddr₃ k i)=Tape.mk₁ [] := by
    let q := oldAddress (oldAddress (engineAddress k 0 i))
    have D : warmResetDisposable₃ k q=true := by
      unfold warmResetDisposable₃
      apply decide_eq_true
      left
      have H := i.isLt
      change 0*engineSpan k+i.val<3*engineSpan k
      omega
    refine Virgin q D ?_
    intro E
    apply I
    apply Fin.ext
    have H := congrArg (fun j : Fin (tapes₃ k) => j.val) E
    change 0*engineSpan k+i.val=0*engineSpan k+1 % engineSpan k at H
    change i.val=1 % engineSpan k
    simpa only [Nat.zero_mul,Nat.zero_add] using H
  have Init := warmSquareLoaderView_initial₃ hk marker pay Wire Blank
  have Load : WarmSquareSerialLive (residentDenseSource k hk Hk) (3*denseFieldSize pay+36)
      (warmSquareLoaderView₃ hk marker) (residentDenseLoadReadyAt k hk pay) := by
    rw [Init]
    exact mountedResidentDenseLoadOnlyAt k hk Hk pay
  obtain ⟨T,_,_,Uniform,Loaded,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,next,_,Tail,Own⟩ :=
    mountedWarmSquare_roundFromAdmitted₃ hk Hk e a he ha R F B DR MonicF DegreeF DB InverseB
      Safe start 0 marker Admit Load Owners FKeep Virgin
  refine ⟨T,next,Loaded,?_,Own,Uniform⟩
  have Cut := Tail.2.1
  change WarmSquareSerialLive M (0+T+(3*T+4)+warmSerialClock₃ pay'+(packet'.length+1))
    (.inr .markerReady,marker) (.inr .markerReady,next) at Cut
  rw [Nat.zero_add,Nat.add_assoc (T+(3*T+4)) (warmSerialClock₃ pay') (packet'.length+1)] at Cut
  exact Cut

/-- Compatibility projection of the uniform-clock marker round. -/
private theorem mountedWarmSquare_round₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (R F B : Polynomial (ZMod p))
    (MonicF : F.Monic) (DegreeF : F.natDegree=e+1) (DB : B.natDegree≤e-1)
    (InverseB : (Polynomial.X^e : Polynomial (ZMod p)) ∣ F.reflect (e+1)*B-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (marker : Fin (tapes₃ k+1) → Tape Bool)
    (Owned : WarmSquareMarkerRoundInv₃ e a R F B marker) :
    let M := warmSquareNextC0Machine₃ hk Hk
    let pay := warmSerialFixedFPayload₃ (k:=k) e a R none
    let R' := (R*R) %ₘ F
    let pay' := warmSerialFixedFPayload₃ (k:=k) e a R' none
    let packet' := bootWire (List.ofFn pay')
    let SClock := warmSerialClock₃ pay'+(packet'.length+1)
    ∃ (T : Nat) (next : Fin (tapes₃ k+1) → Tape Bool),
      3*denseFieldSize pay+36≤T ∧
      WarmSquareSerialLive M (T+(3*T+4)+SClock)
        (.inr .markerReady,marker) (.inr .markerReady,next) ∧
      WarmSquareMarkerRoundInv₃ e a R' F B next := by
  obtain ⟨T,next,Loaded,Cut,Own,_⟩ :=
    mountedWarmSquare_roundClock₃ hk Hk e a he ha R F B MonicF DegreeF DB InverseB Safe marker Owned
  refine ⟨T,next,Loaded,?_,Own⟩
  exact Cut


end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.ColdFinalRelay
