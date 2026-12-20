import FactorizationAlgebra.ConductorSplitSite
import PrimeFieldFactorization.ConductorPacketBootstrap

namespace PrimeFieldFactorization.ConductorPacketBootstrap
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ConductorPacketBootstrap
open PrimeFieldFactorization.ConductorSplitSite (Site)

private theorem word_value (n a : Nat) (fit : a<2^n) : represented id (canonicalBits n a)=a := by
  simpa only [canonicalBits,represented_map,id_eq] using
    (encode_read n a 0 0 fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

/-- The split-site certificate is a supplied setup input, not a root
finder. Actual framed bits are for that authenticated orientation.
The physical roots prepared from those bits are the very roots used
by the cold-entry stream and remain mounted at its boundary. -/
theorem authenticated_split_stream (n q T N : Nat) [Fact (Nat.Prime q)] (s : Site q T N)
    (past rest : List Token) (history : Port → List Bool) (tail : List Cell) (h : Header)
    (ps : List ConductorRepeatedPacketClock.Packet) (endings : ConductorRepeatedPacketClock.Tails)
    (F : h.framed (endings.stream ps)) (hq : q<2^n) :
    let input := columns n q s.left.val s.right.val
    let endSetup : Cursor := ⟨.close::(input.reverse++past),rest⟩
    ∃ d : ConductorRepeatedPacketClock.Carry,
      ConductorRepeatedPacketClock.Stable d n q s.left.val s.right.val
        (ConductorRepeatedPacketClock.fold q s.left.val s.right.val ps (1,1)) tail
        (history (.modulus .residentL)) (history (.modulus .residentR)) ∧
      ConductorRepeatedPacketClock.Framed d endings ∧
      ((represented id d.masters.left.rest : Nat) : ZMod q)=s.left ∧
      ((represented id d.masters.right.rest : Nat) : ZMod q)=s.right ∧
      ChargedSegment PrimeFieldTapeLedger.ReducedAddTape.ConductorPacketBootstrap.tick (.loading (startSetup ⟨past,input++ .close::rest⟩ history tail) h)
        (.running (.ready d) endSetup) [] ((bootCost n+1)+ConductorRepeatedPacketClock.streamCost n ps) := by
  have Q : 1<q := (Fact.out : Nat.Prime q).one_lt
  have L : s.left.val<q := ZMod.val_lt _
  have R : s.right.val<q := ZMod.val_lt _
  obtain ⟨d,D,G,_,E⟩ := run_from_setup past rest history tail n q s.left.val s.right.val h ps endings F hq Q L R
  refine ⟨d,D,G,?_,?_,E⟩
  · rw [D.rootL,word_value n s.left.val (Nat.lt_trans L hq),ZMod.natCast_zmod_val]
  · rw [D.rootR,word_value n s.right.val (Nat.lt_trans R hq),ZMod.natCast_zmod_val]

end PrimeFieldFactorization.ConductorPacketBootstrap
