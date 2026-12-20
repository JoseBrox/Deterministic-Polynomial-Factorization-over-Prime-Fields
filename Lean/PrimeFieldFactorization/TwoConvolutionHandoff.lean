import PrimeFieldFactorization.TwoConvolutionTerms
namespace PrimeFieldTapeLedger.ReducedAddTape

theorem nextTerm_power (r : CycleFrame) (pow mul : WordHead) :
    (selectRoles (selectNextTerm r pow mul).roles (selectNextTerm r pow mul).tapes).t1 = pow := by
  simp [selectNextTerm,select_issue]

theorem nextTerm_overwrite (r : CycleFrame) (px py qx qy : WordHead) :
    selectNextTerm (selectNextTerm r px py) qx qy = selectNextTerm r qx qy := by
  simp [selectNextTerm,select_issue]

def stageFrame (r : CycleFrame) (px py : WordHead) (l : List Cell) : CycleFrame :=
  { selectNextTerm r px py with left := l }

theorem stageFrame_again (r : CycleFrame) (px py qx qy : WordHead) (l l' : List Cell) :
    stageFrame (stageFrame r px py l) qx qy l' = stageFrame r qx qy l' := by
  simp [stageFrame,selectNextTerm,select_issue]

theorem handoffRead_twoTerm (r : CycleFrame) (addr : WordHead) (lx ly rx ry : List PackedCell)
    (xs ys prev px py out : List Bool) (l : List Cell)
    (hy : ys.length = xs.length) (hp : prev.length = xs.length) :
    execute twoTermTick (xs.length+1)
      (.read (stageFrame r ⟨px,prev⟩ ⟨py,[]⟩ l)
        ⟨addr,⟨lx,packet xs++rx⟩,⟨ly,packet ys++ry⟩⟩ out) =
      (.back (stageFrame r ⟨xs.reverse++px,[]⟩ ⟨ys.reverse++py,[]⟩
        (List.replicate xs.length (.done (zeroCell false))++l))
        ⟨addr,⟨(packet xs).reverse++lx,rx⟩,⟨(packet ys).reverse++ly,ry⟩⟩ out,[]) := by
  induction xs generalizing ys prev px py lx ly l with
  | nil =>
    cases ys with
    | cons => simp at hy
    | nil =>
      cases prev with
      | cons => simp at hp
      | nil =>
        simp [execute,twoTermTick,packet,stageFrame,selectNextTerm,select_issue]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases prev with
      | nil => simp at hp
      | cons z prev =>
        simp only [List.length_cons,Nat.succ_inj] at hy hp
        rw [List.length_cons,execute.eq_2]
        have hStep :
            twoTermTick (.read (stageFrame r ⟨px, z::prev⟩ ⟨py,[]⟩ l)
              ⟨addr,⟨lx,packet (x::xs)++rx⟩,⟨ly,packet (y::ys)++ry⟩⟩ out) =
            (.read (stageFrame r ⟨x::px,prev⟩ ⟨y::py,[]⟩ (.done (zeroCell false)::l))
              ⟨addr,⟨.data x::lx,packet xs++rx⟩,⟨.data y::ly,packet ys++ry⟩⟩ out,[]) := by
          simp [twoTermTick,packet,stageFrame,selectNextTerm,writeRight,select_issue]
        rw [hStep]
        dsimp only
        rw [ih _ _ _ _ _ _ _ hy hp]
        simp [packet,List.reverse_cons,List.append_assoc,List.replicate_succ']

theorem handoffBack_twoTerm (r : CycleFrame) (fr : PackedFrame)
    (xs ys px py ax ay out : List Bool) (h : ys.length = xs.length) :
    execute twoTermTick (xs.length+1)
      (.back (stageFrame r ⟨xs++px,ax⟩ ⟨ys++py,ay⟩
        (List.replicate xs.length (.done (zeroCell false))++[.start])) fr out) =
      (.second (.product (.boundary
        (stageFrame r ⟨px,xs.reverse++ax⟩ ⟨py,ys.reverse++ay⟩ [.start])) fr out),[]) := by
  induction xs generalizing ys ax ay with
  | nil =>
    cases ys with
    | cons => simp at h
    | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons,Nat.succ_inj] at h
      rw [List.length_cons,execute.eq_2]
      have hStep :
          twoTermTick (.back (stageFrame r ⟨(x::xs)++px,ax⟩ ⟨(y::ys)++py,ay⟩
            (List.replicate (xs.length+1) (.done (zeroCell false))++[.start])) fr out) =
          (.back (stageFrame r ⟨xs++px,x::ax⟩ ⟨ys++py,y::ay⟩
             (List.replicate xs.length (.done (zeroCell false))++[.start])) fr out,[]) := by
        simp [twoTermTick,stageFrame,selectNextTerm,select_issue,List.replicate_succ,moveLeft]
      rw [hStep]
      dsimp only
      rw [ih _ _ _ h]
      simp [List.reverse_cons,List.append_assoc]

theorem stageFrame_preserves (r : CycleFrame) (px py : WordHead) (l : List Cell) :
    (selectRoles (stageFrame r px py l).roles (stageFrame r px py l).tapes).t0 =
        (selectRoles r.roles r.tapes).t0 ∧
    (selectRoles (stageFrame r px py l).roles (stageFrame r px py l).tapes).t2 =
        (selectRoles r.roles r.tapes).t2 ∧
    (stageFrame r px py l).modulus = r.modulus ∧ (stageFrame r px py l).here = r.here := by
  simp [stageFrame,selectNextTerm,select_issue]

theorem stageFrame_self (r : CycleFrame) :
    stageFrame r (selectRoles r.roles r.tapes).t1 r.multiplier r.left = r := by
  rcases r with ⟨q,⟨a,b,c⟩,m,y,l,h⟩
  cases q <;> rfl

/-- Starting at the actual first multiply's halted frame, the handoff does
not remount or extract the accumulator. The cost includes the selector
read, copying both next words, the separator, the two simultaneous
rewinds, and the stationary phase switch. -/
theorem twoConvolutionHandoff (r : CycleFrame) (seen : List Bool) (lx ly rx ry : List PackedCell)
    (xs ys prev px py out : List Bool)
    (hy : ys.length = xs.length) (hp : prev.length = xs.length)
    (hold : (selectRoles r.roles r.tapes).t1 = ⟨px,prev⟩)
    (hbit : r.multiplier = ⟨py,[]⟩) (hl : r.left = [.start]) :
    execute twoTermTick (2*xs.length+3)
      (.first (.product (.halted r)
        ⟨⟨seen,[false]⟩,⟨lx,packet xs++rx⟩,⟨ly,packet ys++ry⟩⟩ out)) =
      (.second (.product (.boundary (stageFrame r ⟨px,xs⟩ ⟨py,ys⟩ [.start]))
        ⟨⟨false::seen,[]⟩,⟨(packet xs).reverse++lx,rx⟩,⟨(packet ys).reverse++ly,ry⟩⟩ out),[]) := by
  have E : stageFrame r ⟨px,prev⟩ ⟨py,[]⟩ [.start] = r := by
    rw [← hold, ← hbit, ← hl, stageFrame_self]
  rw [show 2*xs.length+3 = (xs.length+1+(xs.length+1))+1 by omega,execute.eq_2]
  simp only [twoTermTick,WordHead.advance]
  rw [execute_add]
  have HR := handoffRead_twoTerm r ⟨false::seen,[]⟩ lx ly rx ry xs ys prev px py out [.start] hy hp
  rw [E] at HR
  rw [HR]
  dsimp only
  have HB := handoffBack_twoTerm r
    ⟨⟨false::seen,[]⟩,⟨(packet xs).reverse++lx,rx⟩,⟨(packet ys).reverse++ly,ry⟩⟩
    xs.reverse ys.reverse px py [] [] out (by simpa using hy)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at HB
  rw [HB]
  rfl

end PrimeFieldTapeLedger.ReducedAddTape
