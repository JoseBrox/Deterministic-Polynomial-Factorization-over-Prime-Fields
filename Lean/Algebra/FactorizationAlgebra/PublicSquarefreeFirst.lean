import FactorizationAlgebra.PublicQuotientInner

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeFirst

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientComplete (Ports Terminal bank bankRow saved)
open PublicQuotientTerminal (Saved)
open PublicQuotientInner (Decoded)
open PublicQuotientRaw (normPrefix raw rawPorts rawEmitBudget normalized wantGcd)

set_option maxHeartbeats 1500000

/-- Only roles change at entry. The live quotient becomes the
dividend, the unchanged old divisor becomes the new divisor, and
the physically retired remainder lane is the new quotient lane.
The parked normalized input is not used as the new dividend. -/
def inlet (out : Saved) (q : PackedHead) : PublicQuotientLoop.State :=
  .run (.first (.prior (.divide (.running
    (PublicRemainderCycle.body out.row out.g q out.b out.work))) out.x))

inductive State where
  | prior (s : PublicQuotientLoop.State)
  | divide (s : PublicQuotientLoop.State)
  | refused (s : PublicQuotientLoop.State)

def tick : State → State × List Bool
  | .prior (.emit (.ready out q)) => (.divide (inlet out q),[])
  | .prior s => (.refused s,[])
  | .divide s => let v := PublicQuotientLoop.tick s; (.divide v.1,v.2)
  | s@(.refused _) => (s,[])

theorem through_divide (s : PublicQuotientLoop.State) (n : Nat) :
    execute tick n (.divide s)=
      (.divide (execute PublicQuotientLoop.tick n s).1,(execute PublicQuotientLoop.tick n s).2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [execute.eq_2,tick,ih]

theorem enter_ready (out : Saved) (q : PackedHead) :
    execute tick 1 (.prior (.emit (.ready out q)))=(.divide (inlet out q),[]) := rfl

section Field
variable {p : Nat} [Fact p.Prime]

/-- Same exact division proof with an arbitrary parked row. The
dividend here is the newly rebound w, not the parked normalized f.
No live intermediate state is padded or counted as a second cut. -/
private theorem divide_parked (C : Ports) (l : ConductorLiveAccumulation.Layout) (i : Nat)
    (ws gs : List (ZMod p)) (hgs : gs≠[]) (hist : List Bool)
    (spent : C.fixed.spentExponent=⟨hist,[]⟩) (dvd : ofDense (gs++[1]) ∣ ofDense (ws++[1])) :
    PublicQuotientFresh.Emitted C gs (ofDense (ws++[1])) (PublicQuotientFresh.freshInlet C l i ws gs) [] := by
  obtain ⟨t,Z|A⟩ := PublicQuotientFresh.first_cut C l i ws gs hgs hist spent dvd
  · obtain ⟨z,_,Run,balance⟩ := Z
    obtain ⟨cs,n,Q,K,R,V,M,D⟩ := PublicQuotientComplete.finish (C := C)
      (PublicSquarefreeDivision.monic_dense ws) balance
    exact ⟨z,cs,t+(n-1),by simp only [execute_add,Run,PublicQuotientFresh.skip_settled Q,List.nil_append],
      K,R,V,M,D⟩
  · obtain ⟨s,_,_,Run,front⟩ := A
    obtain ⟨z,stamps,T,_,_,balance⟩ := PublicQuotientComplete.complete hgs spent dvd front
    obtain ⟨cs,n,Q,K,R,V,M,D⟩ := PublicQuotientComplete.finish (C := C)
      (PublicSquarefreeDivision.monic_dense ws) balance
    have H : execute PublicQuotientLoop.tick (stamps.sum+n) (PublicQuotientComplete.again C gs s)=
        (.emit (.ready (saved C gs z) (bank cs)),[]) := by
      simp only [execute_add,T.execution,Q,List.nil_append]
    exact ⟨z,cs,t+(stamps.sum+n-1),
      by simp only [execute_add,Run,PublicQuotientFresh.skip_resume H,List.nil_append],K,R,V,M,D⟩

private theorem leading_one_words (xs : List (ZMod p)) (hm : (ofDense xs).Monic)
    (hd : (ofDense xs).natDegree=xs.length-1) : ∃ pre, xs=pre++[1] := by
  induction xs using List.reverseRecOn with
  | nil =>
    have H := hm
    change (([] : List (ZMod p))[(ofDense ([] : List (ZMod p))).natDegree]?.getD 0)=1 at H
    simp at H
  | append_singleton pre a _ =>
    have H := hm
    change (pre++[a])[(ofDense (pre++[a])).natDegree]?.getD 0=1 at H
    rw [hd] at H
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel] at H
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at H
    have E : a=1 := H
    exact ⟨pre,by rw [E]⟩

private theorem gcd_eq_right_of_dvd {w c : (ZMod p)[X]} (hc : c.Monic) (D : c ∣ w) :
    normalize (EuclideanDomain.gcd w c)=c :=
  (normalize_eq_normalize (EuclideanDomain.gcd_dvd_right _ _)
    (EuclideanDomain.dvd_gcd D dvd_rfl)).trans hc.normalize_eq_self

/-- Exact first semantic filtration action in the supported c ∣ w
case. The physically produced z is the original first quotient.
The continued semantic state is (c,1); the 1 is not an output tape. -/
structure FirstAction (F w c z : (ZMod p)[X]) : Prop where
  y_exact : normalize (EuclideanDomain.gcd w c)=c
  z_exact : z=w /ₘ normalize (EuclideanDomain.gcd w c)
  next_c_exact : c /ₘ normalize (EuclideanDomain.gcd w c)=1
  monic : z.Monic
  squarefree : Squarefree z
  reconstruct_w : c*z=w
  reconstruct_input : z*c^2=F
  progress : c.natDegree+(1 : (ZMod p)[X]).natDegree<w.natDegree+c.natDegree

/-- This is the original tag-one suppression rule, not a factor
stream or a claim that the second inner iteration executed. -/
noncomputable def firstBlock (z : (ZMod p)[X]) : List ((ZMod p)[X]×Nat) :=
  if z=1 then [] else [(z,1)]

/-- The actual semantic first invocation uses precisely the
tag-one block of the quotient unless that quotient is the unit.
The remaining semantic call starts at tag two on (y,c'). -/
theorem first_inner_data (w c : (ZMod p)[X]) (hw : w.Monic) (hc : c.Monic) (h : w≠1) :
    let y := normalize (EuclideanDomain.gcd w c)
    let z := w /ₘ y
    let c' := c /ₘ y
    ∃ (hy : y.Monic) (hc' : c'.Monic),
      let tail := squarefreeInner y c' 2 hy hc'
      let r := squarefreeInner w c 1 hw hc
      (r.emitted,r.residual)=(firstBlock z++tail.emitted,tail.residual) := by
  dsimp only
  rw [squarefreeInner.eq_def w c 1 hw hc]
  simp only [dite_eq_right h,id_eq]
  generalize squarefreeFiltrationStep w c hw hc h = step
  obtain ⟨hy,hz,hm,hwy,hcy,dec,rec⟩ := step
  refine ⟨hy,hm,?_⟩
  by_cases E : w /ₘ normalize (EuclideanDomain.gcd w c)=1
  · simp [firstBlock,E]
  · simp [firstBlock,E]

private theorem action_of_decoded {F : (ZMod p)[X]} {hf : F.Monic} {out : Saved} {q : PackedHead}
    (d : Decoded F hf out q) (nonunit : d.c≠1) (D : d.c ∣ d.w)
    (z : (ZMod p)[X]) (Z : z=d.w /ₘ d.c) : FirstAction F d.w d.c z := by
  have Y := gcd_eq_right_of_dvd d.c_monic D
  have W : d.w≠1 := by
    intro W
    have C : IsUnit d.c := isUnit_of_dvd_one (W ▸ D)
    have Cdeg := Polynomial.isUnit_iff_degree_eq_zero.mp C
    rw [degree_eq_natDegree d.c_monic.ne_zero] at Cdeg
    have E : d.c.natDegree=0 := WithBot.coe_eq_coe.mp Cdeg
    exact nonunit (Polynomial.eq_one_of_monic_natDegree_zero d.c_monic E)
  have old := squarefreeFiltrationStep d.w d.c d.w_monic d.c_monic W
  dsimp only at old
  rw [Y,← Z] at old
  have C : d.c /ₘ d.c=1 := by
    simpa only [mul_one] using (mul_divByMonic_cancel_left (1 : (ZMod p)[X]) d.c_monic)
  rw [C] at old
  obtain ⟨_,M,_,E,_,P,_⟩ := old
  have sw : Squarefree d.w := by
    change Squarefree (ofDense d.wRows)
    rw [d.w_eq]
    exact (squarefreeInitialize p F hf).w_squarefree
  have S : Squarefree z := sw.squarefree_of_dvd ⟨d.c,by rw [← E,mul_comm]⟩
  refine ⟨Y,by rwa [Y],by rwa [Y],M,S,E,?_,P⟩
  calc
    z*d.c^2 = (d.c*z)*d.c := by ring
    _ = F := by rw [E,d.reconstruct]

/-- The actual produced first block has the exact old inner
suppression rule; the old semantic continuation on (c,1) starts
at tag two. This assertion makes no physical continuation claim. -/
theorem FirstAction.inner_data {F : (ZMod p)[X]} {hf : F.Monic} {out : Saved} {q : PackedHead}
    (d : Decoded F hf out q) {z : (ZMod p)[X]} (A : FirstAction F d.w d.c z) :
    let tail := squarefreeInner d.c 1 2 d.c_monic monic_one
    (d.inner.emitted,d.inner.residual)=(firstBlock z++tail.emitted,tail.residual) := by
  have W : d.w≠1 := by
    intro W
    have P := A.progress
    rw [W,natDegree_one] at P
    omega
  have H := first_inner_data d.w d.c d.w_monic d.c_monic W
  dsimp only at H
  have Z := A.z_exact
  have C := A.next_c_exact
  rw [A.y_exact] at Z C H
  rw [← Z,C] at H
  obtain ⟨_,_,E⟩ := H
  exact E

/-- Starting at a decoded actual raw-ready shape, the exact-divisor
first action consumes the old w lane and emits z in the old blank
x lane. The canonical c and parked f stay in their original lanes.
This successful execution has only the exact divisor restriction;
no guessed gcd, w, c, or result is passed to the runtime. -/
theorem from_saved_divisible {F : (ZMod p)[X]} {hf : F.Monic} (C : Ports)
    (gs : List (ZMod p)) (old : Terminal p) (q : PackedHead)
    (d : Decoded F hf (saved C gs old) q) (hgs : gs≠[])
    (hist : List Bool) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (D : d.c ∣ d.w) :
    ∃ (next : Terminal p) (zs : List (ZMod p)) (t : Nat),
      let out := saved C gs old
      let ret := saved C gs next
      execute tick t (.prior (.emit (.ready out q)))=(.divide (.emit (.ready ret (bank zs))),[]) ∧
      ret.row.output=out.row.output ∧ ret.g=out.g ∧
      ret.x=⟨[],[]⟩ ∧ CanonicalDense zs ∧
      readPadded (bank zs).rest=some (zs.length-1,ofDense zs) ∧
      FirstAction F d.w d.c (ofDense zs) := by
  dsimp only
  have H := readPadded_degree d.read_w
  obtain ⟨ws,W⟩ := leading_one_words d.wRows d.w_monic H
  have U : q=bank (ws++[1]) := d.quotient.trans (congrArg bank W)
  have X : d.w=ofDense (ws++[1]) := congrArg ofDense W
  have sameC : ofDense (gs++[1])=d.c := by
    have h := readPadded_padded (gs++[1]) (PublicHigherDerivativeTrim.canonical_kept gs 1 one_ne_zero)
    have E := d.read_c
    change readPadded (paddedCoefficients (gs++[1]))=_ at E
    rw [h] at E
    exact congrArg Prod.snd (Option.some.inj E)
  have dvd : ofDense (gs++[1]) ∣ ofDense (ws++[1]) := by rwa [sameC,← X]
  have cN : d.c≠1 := by
    intro E
    have H := congrArg Polynomial.natDegree (sameC.trans E)
    rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept gs 1 one_ne_zero),natDegree_one] at H
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel] at H
    exact hgs (List.length_eq_zero_iff.mp H)
  have I : inlet (saved C gs old) q=PublicQuotientFresh.freshInlet C old.layout old.pos ws gs := by
    rw [U]
    rfl
  obtain ⟨next,zs,t,R,K,_,Z,M,_⟩ := divide_parked C old.layout old.pos ws gs hgs hist spent dvd
  have A := through_divide (inlet (saved C gs old) q) t
  rw [I,R] at A
  refine ⟨next,zs,1+t,?_,rfl,rfl,rfl,K,readPadded_padded _ K,?_⟩
  · simp only [execute_add,enter_ready,I,A,List.nil_append]
  · have V : ofDense zs=d.w /ₘ d.c := by simpa only [sameC,← X] using Z
    exact action_of_decoded d cN D _ V

/-- Compose with the already verified actual bounded raw predecessor.
The exact-divisor restriction is proof-only, not an arithmetic word
or a signal consumed by the first-action controller. -/
theorem from_raw_divisible (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (deriv : 0<(normalized pre a).derivative.natDegree)
    (nonunit : wantGcd (normalized pre a)≠1)
    (hdiv : let fs := normPrefix pre a
      let s := squarefreeInitialize p (ofDense (fs++[1])) (PublicSquarefreeDivision.monic_dense fs)
      s.c ∣ s.w) :
    let fs := normPrefix pre a
    let F := ofDense (fs++[1])
    ∃ (out ret : Saved) (q : PackedHead) (zs : List (ZMod p)) (ev : List Bool) (t₀ t : Nat)
      (d : Decoded F (PublicSquarefreeDivision.monic_dense fs) out q),
      t₀≤rawEmitBudget pre a ∧
      execute PublicQuotientLoop.tick t₀ (PublicQuotientLoop.fromRaw p (raw pre a))=
        (.emit (.ready out q),ev) ∧
      execute tick t (.prior (.emit (.ready out q)))=(.divide (.emit (.ready ret (bank zs))),[]) ∧
      ret.g=out.g ∧ ret.row.output=bank (fs++[1]) ∧ ret.x=⟨[],[]⟩ ∧
      readPadded (bank zs).rest=some (zs.length-1,ofDense zs) ∧
      FirstAction F d.w d.c (ofDense zs) := by
  dsimp only
  obtain ⟨e,m,gs,z,cs,ev,t₀,tCap,A,_,park,cEq,can,_,wEq⟩ :=
    PublicQuotientRaw.from_raw_bounded pre a ha hn deriv nonunit
  let C := rawPorts pre a e m
  let out := saved C gs z
  let q := bank cs
  let fs := normPrefix pre a
  let F := ofDense (fs++[1])
  let hf : F.Monic := PublicSquarefreeDivision.monic_dense fs
  have cCan := PublicHigherDerivativeTrim.canonical_kept gs (1 : ZMod p) one_ne_zero
  let d : Decoded F hf out q := ⟨cs,gs++[1],rfl,rfl,readPadded_padded _ can,readPadded_padded _ cCan,wEq,cEq⟩
  have hgs : gs≠[] := by
    intro H
    have c0 := cEq
    rw [H,List.nil_append] at c0
    have hd : F=normalized pre a := by
      change ofDense (fs++[1])=_
      rw [← PublicQuotientRaw.normalized_rows pre a ha]
      exact PublicHigherDerivativeGuard.normalized_poly pre a
    have c1 : ofDense ([1] : List (ZMod p))=1 := by
      rw [← Polynomial.C_1]
      ext i
      change ([1] : List (ZMod p))[i]?.getD 0=(Polynomial.C (1 : ZMod p)).coeff i
      rw [coeff_C]
      cases i <;> simp
    rw [c1] at c0
    change 1=wantGcd F at c0
    rw [hd] at c0
    exact nonunit c0.symm
  have D : d.c ∣ d.w := by
    change ofDense (gs++[1]) ∣ ofDense cs
    rw [cEq,wEq]
    exact hdiv
  obtain ⟨next,zs,t,R,P,G,X,_,read,V⟩ :=
    from_saved_divisible C gs z q d hgs e.reverse rfl D
  exact ⟨out,saved C gs next,q,zs,ev,t₀,t,d,tCap,A,R,G,P.trans park,X,read,V⟩

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeFirst
