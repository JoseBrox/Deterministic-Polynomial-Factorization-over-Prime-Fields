import FactorizationAlgebra.PublicQuotientRaw

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientInner

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientComplete (bank)
open PublicQuotientTerminal (Saved)
open PublicQuotientRaw (normPrefix raw rawPorts rawEmitBudget normalized wantGcd)

section Field
variable {p : Nat} [Fact p.Prime]

/-- Reference readings of the two literal rewound lanes of one ready
state. The width-aware parser computes its row count from the cells.
The lanes are not remounted and there is no physical inner transition. -/
structure Decoded (F : (ZMod p)[X]) (hf : F.Monic) (out : Saved) (q : PackedHead) where
  wRows : List (ZMod p)
  cRows : List (ZMod p)
  quotient : q=bank wRows
  divisor : out.g=bank cRows
  read_w : readPadded q.rest=some (wRows.length-1,ofDense wRows)
  read_c : readPadded out.g.rest=some (cRows.length-1,ofDense cRows)
  w_eq : ofDense wRows=(squarefreeInitialize p F hf).w
  c_eq : ofDense cRows=(squarefreeInitialize p F hf).c

variable {F : (ZMod p)[X]} {hf : F.Monic} {out : Saved} {q : PackedHead}

def Decoded.w (d : Decoded F hf out q) : (ZMod p)[X] := ofDense d.wRows
def Decoded.c (d : Decoded F hf out q) : (ZMod p)[X] := ofDense d.cRows

theorem Decoded.reconstruct (d : Decoded F hf out q) : d.w*d.c=F := by
  change ofDense d.wRows*ofDense d.cRows=F
  rw [d.w_eq,d.c_eq]
  exact (squarefreeInitialize p F hf).reconstruct

theorem Decoded.w_monic (d : Decoded F hf out q) : d.w.Monic := by
  change (ofDense d.wRows).Monic
  rw [d.w_eq]
  exact (squarefreeInitialize p F hf).w_monic

theorem Decoded.c_monic (d : Decoded F hf out q) : d.c.Monic := by
  change (ofDense d.cRows).Monic
  rw [d.c_eq]
  exact (squarefreeInitialize p F hf).c_monic

/-- Literally the existing semantic inner invocation on the decoded
polynomials, with initial tag one. It need not and does not compute
factors on a tape. -/
noncomputable def Decoded.inner (d : Decoded F hf out q) :
    SquarefreeInnerResult d.w d.c 1 :=
  squarefreeInner d.w d.c 1 d.w_monic d.c_monic

private theorem inner_data_congr {w c w' c' : (ZMod p)[X]} (hw : w.Monic) (hc : c.Monic)
    (hw' : w'.Monic) (hc' : c'.Monic) (W : w=w') (C : c=c') :
    let a := squarefreeInner w c 1 hw hc
    let b := squarefreeInner w' c' 1 hw' hc'
    (a.emitted,a.residual)=(b.emitted,b.residual) := by
  subst w'
  subst c'
  rfl

theorem Decoded.inner_data_eq_initializer (d : Decoded F hf out q) :
    let s := squarefreeInitialize p F hf
    let r := squarefreeInner s.w s.c 1 s.w_monic s.c_monic
    (d.inner.emitted,d.inner.residual)=(r.emitted,r.residual) :=
  inner_data_congr d.w_monic d.c_monic _ _ d.w_eq d.c_eq

theorem Decoded.w_multiplicity (d : Decoded F hf out q) (g : (ZMod p)[X]) (hg : Irreducible g) :
    multiplicity g d.w=if p ∣ multiplicity g F then 0 else 1 := by
  change multiplicity g (ofDense d.wRows)=_
  rw [d.w_eq]
  exact (squarefreeInitialize p F hf).w_multiplicity g hg

theorem Decoded.reconstruct_inner (d : Decoded F hf out q) :
    (d.inner.emitted.map (fun b => b.1^b.2)).prod*d.inner.residual=F := by
  simpa only [pow_one,d.reconstruct] using d.inner.reconstruct

theorem Decoded.emitted_squarefree (d : Decoded F hf out q) :
    (∀ a ∈ d.inner.emitted, Squarefree a.1) ∧
      d.inner.emitted.Pairwise (fun a b => IsCoprime a.1 b.1) := by
  apply squarefreeInner_emitted_squarefree d.inner
  change Squarefree (ofDense d.wRows)
  rw [d.w_eq]
  exact (squarefreeInitialize p F hf).w_squarefree

private theorem monic_one_dvd (g f : (ZMod p)[X]) (hg : Prime g) (hf : f.Monic) :
    (g ∣ f) ↔ 1≤multiplicity g f := by
  simpa only [pow_one] using
    (FiniteMultiplicity.of_prime_left hg hf.ne_zero).pow_dvd_iff_le_multiplicity (k := 1)

private theorem prime_dvd_blocks {g : (ZMod p)[X]} (hg : Prime g) (as : List ((ZMod p)[X]×Nat)) :
    g ∣ (as.map Prod.fst).prod ↔ ∃ a∈as, g ∣ a.1 := by
  induction as with
  | nil =>
    simp only [List.map_nil,List.prod_nil,List.not_mem_nil,false_and,exists_false]
    exact iff_false_intro (fun h => hg.not_isUnit (isUnit_of_dvd_one h))
  | cons a as ih =>
    simp only [List.map_cons,List.prod_cons,hg.dvd_mul,ih]
    constructor
    · rintro (ha|⟨b,hb,hb'⟩)
      · exact ⟨a,List.mem_cons_self,ha⟩
      · exact ⟨b,List.mem_cons_of_mem _ hb,hb'⟩
    · rintro ⟨b,hb,hb'⟩
      rcases List.mem_cons.mp hb with rfl|hb
      · exact Or.inl hb'
      · exact Or.inr ⟨b,hb,hb'⟩

/-- A prime is seen in this inner result exactly when its input
multiplicity is not divisible by the characteristic; this is not
the support of the full radical. -/
theorem Decoded.emitted_support_iff (d : Decoded F hf out q) (g : (ZMod p)[X]) (hg : Irreducible g) :
    (∃ a∈d.inner.emitted, g ∣ a.1) ↔ ¬p ∣ multiplicity g F := by
  rw [← prime_dvd_blocks hg.prime, d.inner.unweighted,monic_one_dvd g d.w hg.prime d.w_monic,
    d.w_multiplicity g hg]
  by_cases H : p ∣ multiplicity g F <;> simp [H]

private theorem Decoded.mul_count (d : Decoded F hf out q) (g : (ZMod p)[X]) (hg : Irreducible g) :
    multiplicity g F=multiplicity g d.w+multiplicity g d.c := by
  have E := multiplicity_mul hg.prime
    (FiniteMultiplicity.of_prime_left hg.prime (d.reconstruct.symm ▸ hf.ne_zero))
  rw [d.reconstruct] at E
  exact E

theorem Decoded.emitted_tag (d : Decoded F hf out q) (g : (ZMod p)[X]) (hg : Irreducible g)
    {a : (ZMod p)[X]×Nat} (ha : a∈d.inner.emitted) (div : g ∣ a.1) :
    a.2=multiplicity g F ∧ ¬p ∣ a.2 := by
  have pnd := (d.emitted_support_iff g hg).mp ⟨a,ha,div⟩
  have W : multiplicity g d.w=1 := by rw [d.w_multiplicity g hg,ite_eq_right pnd]
  have E := d.inner.tags g hg.prime (by rw [W]) a ha div
  have M := d.mul_count g hg
  rw [W] at M
  exact ⟨E.trans M.symm,by rwa [E.trans M.symm]⟩

theorem Decoded.factor_spec (d : Decoded F hf out q) {a : (ZMod p)[X]×Nat}
    (ha : a∈d.inner.emitted) :
    a.1.Monic ∧ a.1≠1 ∧ Squarefree a.1 ∧ 0<a.2 := by
  obtain ⟨hm,h1⟩ := d.inner.emitted_monic a ha
  have hd : 0<a.1.natDegree := by
    by_contra! h
    exact h1 (Polynomial.eq_one_of_monic_natDegree_zero hm (Nat.eq_zero_of_le_zero h))
  obtain ⟨g,hg,D⟩ := Polynomial.exists_irreducible_of_natDegree_pos hd
  have T := (d.emitted_tag g hg ha D).2
  exact ⟨hm,h1,d.emitted_squarefree.1 a ha,Nat.pos_of_ne_zero (fun Z => T (Z ▸ dvd_zero p))⟩

/-- The residual retains exactly the characteristic-divisible
multiplicities of the original input, not a correction factor
supplied by the caller. -/
theorem Decoded.residual_multiplicity (d : Decoded F hf out q) (g : (ZMod p)[X]) (hg : Irreducible g) :
    multiplicity g d.inner.residual=if p ∣ multiplicity g F then multiplicity g F else 0 := by
  rw [d.inner.residual_multiplicity g hg.prime, d.w_multiplicity g hg]
  by_cases H : p ∣ multiplicity g F
  · have E := d.mul_count g hg
    rw [d.w_multiplicity g hg,ite_eq_left H,zero_add] at E
    simpa only [H,ite_true] using E.symm
  · simp only [H,ite_false,one_ne_zero]

theorem Decoded.residual_derivative_zero (d : Decoded F hf out q) : d.inner.residual.derivative=0 := by
  let s := squarefreeInitialize p F hf
  let r := squarefreeInner s.w s.c 1 s.w_monic s.c_monic
  have E : d.inner.residual=r.residual := congrArg Prod.snd d.inner_data_eq_initializer
  rw [E]
  exact squarefreeResidual_derivative_zero p hf s r

/-- Consume the original bounded raw receipt once. The indicated
ready state's actual q and retained divisor are the inner inputs.
All factor and residual statements after this port are semantic. -/
theorem from_raw_inner (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (deriv : 0<(normalized pre a).derivative.natDegree)
    (nonunit : wantGcd (normalized pre a)≠1) :
    let fs := normPrefix pre a
    let F := ofDense (fs++[1])
    ∃ (out : Saved) (q : PackedHead) (ev : List Bool) (t : Nat),
      t≤rawEmitBudget pre a ∧
      execute PublicQuotientLoop.tick t (PublicQuotientLoop.fromRaw p (raw pre a))=
        (.emit (.ready out q),ev) ∧
      execute PublicQuotientLoop.tick (rawEmitBudget pre a) (PublicQuotientLoop.fromRaw p (raw pre a))=
        (.emit (.ready out q),ev) ∧
      out.row.output=bank (fs++[1]) ∧
      Nonempty (Decoded F (PublicSquarefreeDivision.monic_dense fs) out q) := by
  dsimp only
  obtain ⟨e,m,gs,z,cs,ev,t,cap,A,B,park,cEq,can,_,wEq⟩ :=
    PublicQuotientRaw.from_raw_bounded pre a ha hn deriv nonunit
  let out := PublicQuotientComplete.saved (rawPorts pre a e m) gs z
  let q := bank cs
  have cCan := PublicHigherDerivativeTrim.canonical_kept gs (1 : ZMod p) one_ne_zero
  have qr := readPadded_padded cs can
  have cr := readPadded_padded (gs++[1]) cCan
  exact ⟨out,q,ev,t,cap,A,B,park,⟨⟨cs,gs++[1],rfl,rfl,qr,cr,wEq,cEq⟩⟩⟩

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientInner
