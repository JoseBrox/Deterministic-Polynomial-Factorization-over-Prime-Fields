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
  let p : FixedBitMultitape.Config WarmSerialPhase₃ (tapes₃ k+1) := (warmSerialStart₃,b)
  let r : FixedBitMultitape.Config (WarmSquareSerialTag₃ k hk) (tapes₃ k+1) :=
    (.inl (.inr .resetReady),b)
  let endS : FixedBitMultitape.Config WarmSerialPhase₃ (tapes₃ k+1) := (.markerReady,z)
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
  have Right {u v} (E : S.step u=some v) :
      M.step (Sum.inr u.1,u.2)=some (Sum.inr v.1,v.2) := by
    rcases u with ⟨q,b₀⟩
    apply warmSquareSerial_sameRow (A:=S) (q:=q) (out:=v) ?_ E
    intro t row H R
    change (S.transition q (fun j => (b₀ j).head)).map
      (fun (tag,act) => (Sum.inr tag,act))=some (Sum.inr v.1,row)
    simp only [H,R,Option.map_some]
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
  obtain ⟨Old,_,Alive⟩ := A.runToHalt_spec (warmResetStart₃ hk s) _ _
    (.inr .resetReady,b) Reset
  have P := warmSquareSerial_lift A M Sum.inl (fun E => Left E)
    (T+(3*T+4)) (warmResetStart₃ hk s) Alive
  rw [Old] at P
  change WarmSquareSerialLive M (T+(3*T+4)) start r at P
  refine ⟨P.1,?_⟩
  change WarmSquareSerialLive S i p endS at Serial
  cases i with
  | zero =>
    have H := congrArg Prod.fst Serial.1
    change warmSerialStart₃=WarmSerialPhase₃.markerReady at H
    unfold warmSerialStart₃ at H
    cases H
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
      have Q := warmSquareSerial_lift S M Sum.inr (fun V => Right V) i u Rest.2
      rw [Rest.1] at Q
      have H := Gate E
      have Z : WarmSquareSerialLive M (i+1) r (.inr .markerReady,z) := by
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Start from the original paid fixed-F inlet. The old timed keeper,
    its physical reset and the square serializer use the same mounted
    bank. The last tag is markerReady, not admission to the next C0. -/
private theorem mountedWarmSquareSerial_fixedF₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (he : 0<e) (ha : 0<a)
    (x y F B : Polynomial (ZMod p))
    (DX : x.natDegree≤e) (DY : y.natDegree≤e)
    (MonicF : F.Monic) (DegreeF : F.natDegree=e+1) (DB : B.natDegree≤e-1)
    (InverseB : (X^e : (ZMod p)[X]) ∣ F.reflect (e+1)*B-1)
    (Safe : (e+1)*(p-1)^2<2^(rawWidth p+a))
    (s : Fin (tapes k) → Tape Bool) :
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
      ∀ j, j≠warmSerialC0Input₃ k → j≠warmSerialMark₃ k →
        (∀ v, j≠warmSerialOperand₃ k v) → out j=ready j := by
  intro m w n h seed div pad pay₀ l₁ b₀
    Wire0 Work0 Peers Loans StartA Tmp Mark High Ftail CountTail QTail R pay packet SClock M start
  obtain ⟨t₀,r₁,t₁,r₂,t₂,rA,rZ,i,j,old,_,_,_,_,Timed,_,Carry,_,LoanOut,_,TailOut,Spent,PaidLoad⟩ :=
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
  exact ⟨T,ready,out,Timed.1,Exact.1,Exact.2,OWire,OMark,ORaw,Tick,
    fun q JW JM JR => (RetireFrame q JM JR).trans (SerialFrame q JW JM)⟩

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.ColdFinalRelay
