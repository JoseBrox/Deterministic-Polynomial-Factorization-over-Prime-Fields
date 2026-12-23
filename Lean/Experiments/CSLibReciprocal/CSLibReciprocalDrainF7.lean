import CSLibReciprocalDrain
import CSLibReciprocalAdapterF7

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

private def f7ResidueBits : List Bool :=
  [true,false,false,false,false,false,true,true,false]

private theorem mk₁_nth_nat (l : List Bool) (j : Nat) :
    (Tape.mk₁ l).nth (j:ℤ) = l.getD j false := by
  rw [Tape.mk₁,Tape.mk₂,Tape.mk'_nth_nat,Turing.ListBlank.nth_mk]
  exact (List.getD_default_eq_getI (n:=j) l).symm

set_option maxRecDepth 10000 in
/-- The actual F7 two-work-tape simulator's ready layout feeds the
physical drain. All original encoded tracks on A stay unchanged;
the ordinary 19-bit output is now literal on the same B tape. -/
theorem actual_f7_mounted_drain :
    ∃ (M : FixedBitMultitape
          ((PrepackedControl 7 (ToomFixedBatchControl 2 (by decide))) ⊕ PrepackedDrainPhase) 658)
      (b : List Bool) (out : FixedBitMultitape.Config _ 658)
      (budget t J T J' : Nat),
      b.length=181 ∧
      let s := prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 b)
      M.runToHalt budget s = some (t,out) ∧
      T ≤ (80*658+2)*(t+2)*(Nat.log 2 (t+2)+1) ∧
      let c₀ := image (some s.1) s.2 (fun _ => 0)
      let o := (machine M s.1).hennieStearns.runFrom (recordedCfg c₀ J) T
      o.state = some (.apply none) ∧ o.output = [] ∧
      ∃ (U : Nat) (x : ℤ),
        U ≤ zs J'+24 ∧ U ≤ max (zs J) (T+1)+24 ∧
        (drainMachine (0 : Fin 658)).runFrom (drainStart o) U =
          drainBoard .done (o.workTapes 0)
            (drainTape false [true,true,true,false,true,false,true,false,true,false,
              true,false,true,true,true,true,true,false,false]) x 1 := by
  obtain ⟨M,b,out,budget,t,J,T,J',Z,p,Size,Run,Bound,Rep,Phase,Stream,Output⟩ :=
    actual_f7_recorded_reciprocal
  obtain ⟨U,x,_,_,B,H⟩ := mountedDrain Rep (0 : Fin 658) f7ResidueBits (fun j => by
    rw [Output (j:ℤ)]
    exact mk₁_nth_nat _ j)
  have Ext := drainExtent_le _ _ _ _ Z J J' T rfl rfl
    (congrArg (fun c => c.workTapes 0) Rep.eq) rfl
  refine ⟨M,b,out,budget,t,J,T,J',Size,Run,Bound,Phase,Stream,U,x,B,?_,H⟩
  have K : (prepackedField f7ResidueBits).length=19 := rfl
  rw [K] at B
  omega

private def shortSource : Cfg 1 Unit (Option Unit) [] :=
  image (Q:=Unit) none (fun _ => Tape.mk₁ [true,false,false]) (fun _ => 0)

private def shortTracks (i : Fin 1) : ZTrack Unit :=
  ZTrack.ofTape (shortSource.workTapes i) (shortSource.workTapePos i)

private theorem short_rep :
    Rep shortSource shortTracks 0 (recordedCfg shortSource 0) := by
  have B (i : Fin 1) (u : ℤ) (E : 2^0 ≤ (u-shortSource.workTapePos i).natAbs) :
      shortSource.workTapes i u = none := by
    have H : u ≠ 0 := by intro I; subst u; contradiction
    change letter ((Tape.mk₁ [true,false,false]).nth (u-0)) = none
    rw [sub_zero]
    cases u with
    | ofNat u =>
      cases u with
      | zero => exact (H rfl).elim
      | succ u =>
        change letter ((Tape.mk₁ [true,false,false]).nth ((u+1:Nat):ℤ)) = none
        rw [mk₁_nth_nat _ (u+1),List.getD_cons_succ]
        cases u with
        | zero => rfl
        | succ u => cases u <;> rfl
    | negSucc u => rfl
  exact ⟨fun i => ZTrack.valid_ofTape (B i),fun i => ZTrack.agree_ofTape (B i),rfl,rfl⟩

/-- One physically stored true tag, followed by no packed zone at
all: the real machine appends an implicit false digit and delimiter,
then rewinds B and clears its old home cell. -/
theorem actual_short_implicit_zero_drain :
    (drainMachine (0 : Fin 1)).runFrom (drainStart (recordedCfg shortSource 0)) 9 =
      drainBoard .done ((recordedCfg shortSource 0).workTapes 0) (drainTape false [true,false,false]) 1 1 := by
  have E (j : Nat) : recordedBit (shortTracks 0) 0 j = (prepackedField [false]).getD j false := by
    rw [recordedBit_eq short_rep 0 (j:ℤ)]
    exact mk₁_nth_nat _ j
  obtain ⟨T,x,Clock,At,_,Run⟩ := mountedDrain short_rep (0 : Fin 1) [false] E
  have K : T=9 := Clock.trans rfl
  have P : x=1 := At.trans rfl
  simpa only [K,P,prepackedField] using Run

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
