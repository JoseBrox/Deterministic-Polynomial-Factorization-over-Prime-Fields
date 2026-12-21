import FactorizationAlgebra.PublicHigherDerivativeGuard

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeGuard
open PrimeFieldFactorization Polynomial PublicFactorInputCodec

namespace PublicHigherDerivativeGuardKernelFixture

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private def ps2 : List Bool := [false,true]

private def p2 (middle : Bool) : List PackedCell :=
  packet [true,false]++packet [middle,false]++packet [true,false]

private theorem exponent2 (e : List Bool) (h : e.length=2)
    (v : ResultReissue.exponentFold e 0=0) : e=[false,false] := by
  cases e with
  | nil => simp at h
  | cons a e =>
    cases e with
    | nil => simp at h
    | cons b e =>
      cases e with
      | cons c e => simp at h
      | nil =>
        cases a <;> cases b <;> simp_all [ResultReissue.exponentFold,bitN]

/-- At physical index 1 in F₂ the counter contains 1. This zero
coefficient passes, and the same occupied counter is restored to the
mounted ruler's actual bits 2 after one complete 7-tick packet.
There is both older scratch history and a remaining unread record. -/
theorem wrap2 :
    execute scanTick 7
      ⟨.next,false,⟨[.sep],packet [false,false]++packet [true,false]⟩,
        ⟨[],ps2⟩,⟨[true,false],[true,false]⟩⟩ =
      (⟨.next,false,⟨[.sep,.data false,.data false,.sep],packet [true,false]⟩,
        ⟨[],ps2⟩,⟨[true,false],ps2⟩⟩,[]) := rfl

/-- Literal first boundary of the combined transition clock, with a
genuine F₂ higher input and no abstract derivative callback. -/
theorem pure2 :
    ∃ t ≤ 1600, ∃ (r : PublicHigherNormalizeRows.Row) (out : List Bool),
      execute PublicHigherDerivativeGuard.tick t (fromRaw 2 [true,false,true]) = (.ready true r,out) ∧
      r.input=⟨[],p2 false⟩ ∧ r.output=⟨[],p2 false⟩ ∧ r.frame.modulus=⟨[],ps2⟩ ∧
      (selectRoles r.frame.roles r.frame.tapes).t2.rest=[] := by
  obtain ⟨e,r,out,z,he,hlen,pk,modulus,ip,blank,_,_,flag,t,ht,H⟩ :=
    raw_guard ([1,0] : List (ZMod 2)) 1 (by decide) (by decide)
  have heq : e=[false,false] := exponent2 e hlen he
  subst e
  have nz : normalizedCoeffs ([1,0] : List (ZMod 2)) 1 = [1,0,1] := by simp [normalizedCoeffs]
  have E : z=true := by rw [flag,nz]; decide
  have P : PublicHigherNormalizeRows.packetResult ([1,0] : List (ZMod 2)) 1 = p2 false := by
    change paddedCoefficients (normalizedCoeffs ([1,0] : List (ZMod 2)) 1) = _
    rw [nz]
    decide
  rw [P] at pk
  have raw : (PublicHigherLeadingCapture.words ([1,0] : List (ZMod 2)) 1).flatten = [true,false,true] := by decide
  rw [E,raw] at H
  exact ⟨t,ht.trans (by decide),r,out,H,ip,pk,modulus,blank⟩

/-- The extra actual X coefficient causes the opposite tag on the same
characteristic and physical width; the accepted packet and ruler still
rewind and the temporary counter is genuinely erased. -/
theorem regular2 :
    ∃ t ≤ 1600, ∃ (r : PublicHigherNormalizeRows.Row) (out : List Bool),
      execute PublicHigherDerivativeGuard.tick t (fromRaw 2 [true,true,true]) = (.ready false r,out) ∧
      r.input=⟨[],p2 true⟩ ∧ r.output=⟨[],p2 true⟩ ∧ r.frame.modulus=⟨[],ps2⟩ ∧
      (selectRoles r.frame.roles r.frame.tapes).t2.rest=[] := by
  obtain ⟨e,r,out,z,he,hlen,pk,modulus,ip,blank,_,_,flag,t,ht,H⟩ :=
    raw_guard ([1,1] : List (ZMod 2)) 1 (by decide) (by decide)
  have heq : e=[false,false] := exponent2 e hlen he
  subst e
  have nz : normalizedCoeffs ([1,1] : List (ZMod 2)) 1 = [1,1,1] := by simp [normalizedCoeffs]
  have E : z=false := by rw [flag,nz]; decide
  have P : PublicHigherNormalizeRows.packetResult ([1,1] : List (ZMod 2)) 1 = p2 true := by
    change paddedCoefficients (normalizedCoeffs ([1,1] : List (ZMod 2)) 1) = _
    rw [nz]
    decide
  rw [P] at pk
  have raw : (PublicHigherLeadingCapture.words ([1,1] : List (ZMod 2)) 1).flatten = [true,true,true] := by decide
  rw [E,raw] at H
  exact ⟨t,ht.trans (by decide),r,out,H,ip,pk,modulus,blank⟩

end PublicHigherDerivativeGuardKernelFixture
