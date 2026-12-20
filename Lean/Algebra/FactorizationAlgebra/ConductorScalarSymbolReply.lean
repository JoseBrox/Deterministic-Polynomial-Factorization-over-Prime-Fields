import FactorizationAlgebra.ConductorReferenceClock
import PrimeFieldFactorization.SetupScalarSymbolReply

namespace PrimeFieldFactorization.ConductorScalarSymbolReply
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (exponentFold)
open PrimeFieldSetupLedger.ScalarSymbolReply
open PrimeFieldSetupLedger.TrialPrimeReply (Trial)
open PrimeFieldSetupLedger.GateReply (Query Event GateState)
open ConductorFlagTape (In)
open ConductorScan (arithmeticGate arithmeticGate_valuationOne)
open ConductorFixedScan (symbolFlag)
open ConductorFixedAssembly (Fixed assemble assemble_conjugate assemble_eval evalFixed probe_iff_fixed)
open QuadraticConductorSymbol (A image poly)
open QuadraticConductorUnit (conj conjugate_product normWord unit_iff_norm_nonzero)
open ConductorSplitSite (Site)

private theorem assemble_left (q T N : Nat) [Fact q.Prime] (s : Site q T N) (xs : Fixed) :
    s.atLeft (image q T N (assemble q T N xs).1) = evalFixed q T s.left xs :=
  assemble_eval q T N s.left (by rw [s.factor]; simp [Polynomial.IsRoot]) xs

private theorem assemble_right (q T N : Nat) [Fact q.Prime] (s : Site q T N) (xs : Fixed) :
    s.atRight (image q T N (assemble q T N xs).1) = evalFixed q T s.right xs :=
  assemble_eval q T N s.right (by rw [s.factor]; simp [Polynomial.IsRoot]) xs

/-- On an authentic split site, precisely the two numerator coordinates
detect the existing assembled denominator's unit condition. No quotient
division or full quadratic powering is needed for the final test. -/
theorem site_unit (q T N : Nat) [Fact q.Prime] (s : Site q T N) (xs : Fixed) :
    IsUnit (image q T N (assemble q T N xs).2) ↔
      evalFixed q T s.left xs ≠ 0 ∧ evalFixed q T s.right xs ≠ 0 := by
  let v := assemble q T N xs
  let a := image q T N v.1
  let d := image q T N v.2
  let sw : Site q T N := ⟨s.right,s.left,Ne.symm s.distinct,
    by rw [add_comm,s.trace_eq],by rw [mul_comm,s.norm_eq]⟩
  have hd : d=conj q T N a := assemble_conjugate q T N xs
  have D₁ : s.atLeft d = evalFixed q T s.right xs := by
    rw [hd,s.conjugate_coordinate]
    exact assemble_right q T N s xs
  have D₂ : s.atRight d = evalFixed q T s.left xs := by
    have H : s.atRight (conj q T N a)=s.atLeft a := sw.conjugate_coordinate a
    rw [hd,H]
    exact assemble_left q T N s xs
  have normLower : normWord q T N v.2 < q := Nat.mod_lt _ (Fact.out : q.Prime).pos
  have K : (normWord q T N v.2 : ZMod q) =
      evalFixed q T s.right xs * evalFixed q T s.left xs := by
    have E := congrArg s.atLeft (conjugate_product q T N v.2)
    change s.atLeft (d*conj q T N d) = _ at E
    rw [map_mul,s.conjugate_coordinate,D₁,D₂] at E
    simpa [ConductorSplitSite.Site.atLeft,ConductorSplitSite.Site.atRoot,AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_of] using E.symm
  have C : normWord q T N v.2 ≠ 0 ↔ (normWord q T N v.2 : ZMod q) ≠ 0 := by
    have H := not_congr (ZMod.val_eq_zero (normWord q T N v.2 : ZMod q))
    rwa [ZMod.val_natCast_of_lt normLower] at H
  rw [unit_iff_norm_nonzero,C,K,mul_ne_zero_iff]
  exact and_comm

private theorem pow_nz {q : Nat} [Fact q.Prime] (z : ZMod q) {e : Nat} (he : 0<e) :
    z^e ≠ 0 ↔ z ≠ 0 := by
  refine ⟨fun h z0 => h ?_,fun h => pow_ne_zero _ h⟩
  rw [z0,zero_pow (Nat.ne_of_gt he)]

/-- Connect exactly the existing executable symbol to the two scalar
modular powers, including rejection of nonunit assembled denominators.
The site and authentic scalar evaluations are not manufactured by this
arithmetic path. -/
theorem scalarFlag (q r T N : Nat) [Fact q.Prime] (s : Site q T N) (xs : Fixed)
    (rBig : 1<r) (rdvd : r∣q-1) :
    let e := (q-1)/r
    let x := (evalFixed q T s.left xs).val
    let y := (evalFixed q T s.right xs).val
    symbolFlag r T N xs q e = decide (x^e%q ≠ 0 ∧ y^e%q ≠ 0 ∧ x^e%q ≠ y^e%q) := by
  let e := (q-1)/r
  let A := evalFixed q T s.left xs
  let B := evalFixed q T s.right xs
  let x := A.val
  let y := B.val
  have hp := (Fact.out : q.Prime).pos
  have hq := (Fact.out : q.Prime).one_lt
  let _ : NeZero q := ⟨by omega⟩
  have e0 : 0<e := Nat.div_pos (Nat.le_of_dvd (by omega) rdvd) (by omega)
  have xu : ((x^e%q : Nat) : ZMod q) = A^e := by simp [x,ZMod.natCast_mod,Nat.cast_pow]
  have yu : ((y^e%q : Nat) : ZMod q) = B^e := by simp [y,ZMod.natCast_mod,Nat.cast_pow]
  have X : x^e%q=(A^e).val := (ZMod.val_natCast_of_lt (Nat.mod_lt _ hp)).symm.trans (congrArg ZMod.val xu)
  have Y : y^e%q=(B^e).val := (ZMod.val_natCast_of_lt (Nat.mod_lt _ hp)).symm.trans (congrArg ZMod.val yu)
  have EQ : (A^e).val=(B^e).val ↔ A^e=B^e := by
    constructor
    · intro h
      simpa only [ZMod.natCast_zmod_val] using congrArg (fun a : Nat => (a : ZMod q)) h
    · exact congrArg ZMod.val
  have S := probe_iff_fixed q r T N s xs
  change symbolFlag r T N xs q e = true ↔
    (1<q ∧ 1<r ∧ (q-1)%r=0 ∧ IsUnit (image q T N (assemble q T N xs).2)) ∧ A^e≠B^e at S
  change symbolFlag r T N xs q e = decide (x^e%q ≠ 0 ∧ y^e%q ≠ 0 ∧ x^e%q ≠ y^e%q)
  apply Bool.eq_iff_iff.mpr
  have L₁ : (A^e).val ≠ 0 ↔ A^e ≠ 0 := not_congr (ZMod.val_eq_zero _)
  have L₂ : (B^e).val ≠ 0 ↔ B^e ≠ 0 := not_congr (ZMod.val_eq_zero _)
  have L₃ : (A^e).val ≠ (B^e).val ↔ A^e ≠ B^e := not_congr EQ
  rw [S,decide_eq_true_eq,X,Y,L₁,L₂,L₃,pow_nz A e0,pow_nz B e0,site_unit q T N s xs]
  simp [hq,rBig,Nat.mod_eq_zero_of_dvd rdvd,A,B,and_assoc]

open PrimeFieldFactorization.ConductorReferenceClock (Input Ending)

/-- A continuation of the real common-clock split endpoint. The active
state is literally its successful ending; the charged symbol controller
takes its scalar inputs and exponent as authenticated mounted bits.
For an accepted symbol it physically rewinds the full predicate stream
into the parser's ready position. It never trusts a provided symbol bit. -/
theorem finish_symbol (clock : Input) (fit : clock.Fits)
    {T N : Nat} [Fact clock.q.Prime] (s : Site clock.q T N) (xs : Fixed)
    (hg : arithmeticGate clock.d clock.q)
    (u v : ConductorScalarSymbolTape.Mount) (bs : List Bool)
    (he : exponentFold bs 0=(clock.q-1)/clock.d.r)
    (g : GateState) (work : Trial) (r : CycleFrame) (base exp : WordHead) :
    let w := clock.w
    let q := clock.q
    let x := (evalFixed q T s.left xs).val
    let y := (evalFixed q T s.right xs).val
    let b := symbolFlag clock.d.r T N xs q ((q-1)/clock.d.r)
    let oracleFree : Scalar := ConductorScalarSymbolTape.mounted u v w q x y bs
    let frozen : Frozen := ⟨.done true r base exp,work,⟨[(.prime,true)],[]⟩⟩
    let final := if b then readyAt g clock.p clock.raw clock.external else framedAt g clock.p clock.raw clock.external false
    ∃ sa sb, ChargedSegment PrimeFieldSetupLedger.ScalarSymbolReply.tick
      (.entry (Ending.controller clock (.split g work true r base exp)) oracleFree)
      (.returned final frozen (.done b sa sb) ⟨[(.symbol,b)],[]⟩)
      [.raw (.reply .symbol) b] (1+(ConductorScalarSymbolTape.cost w bs+1)+2+
        if b then clock.p.length+6 else 0) := by
  let q := clock.q
  let w := clock.w
  let x := (evalFixed q T s.left xs).val
  let y := (evalFixed q T s.right xs).val
  let b := symbolFlag clock.d.r T N xs q ((q-1)/clock.d.r)
  let a := ConductorScalarSymbolTape.mounted u v w q x y bs
  let f : Frozen := ⟨.done true r base exp,work,⟨[(.prime,true)],[]⟩⟩
  have hq := (Fact.out : q.Prime).one_lt
  let _ : NeZero q := ⟨by omega⟩
  have hx : x<q := ZMod.val_lt _
  have hy : y<q := ZMod.val_lt _
  have rdvd := (arithmeticGate_valuationOne clock.d q fit.rBig hg).1
  have B : b=decide (x^(exponentFold bs 0)%q ≠ 0 ∧ y^(exponentFold bs 0)%q ≠ 0 ∧
      x^(exponentFold bs 0)%q ≠ y^(exponentFold bs 0)%q) := by
    rw [he]
    exact scalarFlag q clock.d.r T N s xs (by have := fit.rBig; omega) rdvd
  obtain ⟨sa,sb,H⟩ := ConductorScalarSymbolTape.mounted_symbol u v w q x y bs fit.qFit hq hx hy
  have H' : ChargedSegment ConductorScalarSymbolTape.tick a (.done b sa sb) []
      (ConductorScalarSymbolTape.cost w bs) := by simpa only [B] using H
  have R := live_symbol b g clock.p clock.raw clock.external r base exp work ⟨[(.prime,true)],[]⟩ H'
  change ∃ sa sb, ChargedSegment PrimeFieldSetupLedger.ScalarSymbolReply.tick
    (entryAt g clock.p clock.raw clock.external r base exp work ⟨[(.prime,true)],[]⟩ a)
    (.returned (if b then readyAt g clock.p clock.raw clock.external
      else framedAt g clock.p clock.raw clock.external false) f (.done b sa sb) ⟨[(.symbol,b)],[]⟩)
    [.raw (.reply .symbol) b] (1+(ConductorScalarSymbolTape.cost w bs+1)+2+
      if b then clock.p.length+6 else 0)
  cases h : b with
  | false =>
    rw [h] at R
    refine ⟨sa,sb,?_⟩
    simpa only [h,↓reduceIte,Nat.add_zero,Bool.false_eq_true] using R
  | true =>
    rw [h] at R
    have J : ChargedSegment PrimeFieldSetupLedger.ScalarSymbolReply.tick
        (.returned (framedAt g clock.p clock.raw clock.external true) f (.done true sa sb) ⟨[(.symbol,true)],[]⟩)
        (.returned (readyAt g clock.p clock.raw clock.external) f (.done true sa sb) ⟨[(.symbol,true)],[]⟩)
        [] (clock.p.length+6) := ⟨clock.p.length+6,Nat.le_refl _,rewind_accepted _ _ _ _ _ _⟩
    refine ⟨sa,sb,?_⟩
    simpa only [h,↓reduceIte,List.append_nil] using R.join J

end PrimeFieldFactorization.ConductorScalarSymbolReply
