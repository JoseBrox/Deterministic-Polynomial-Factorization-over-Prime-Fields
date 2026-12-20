import PrimeFieldFactorization.PackedCoeffProduct

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive RadixEmitPhase where
  | start | copy | pad | padBack | wordBack | outputBack | ready | bad

structure RadixEmitter where
  phase : RadixEmitPhase
  raw : WordHead
  width : WordHead
  padding : WordHead
  out : WordHead

/-- Four actual heads. The two read-only rulers give the payload width and
zero padding; both are rewound for every input coefficient. The result is
one separator-free little-endian integer buffer. -/
def radixEmitTick (s : RadixEmitter) : RadixEmitter × List Bool :=
  match s.phase with
  | .start =>
    match s.raw.rest with
    | [] => ({s with phase := .outputBack},[])
    | _::_ => ({s with phase := .copy},[])
  | .copy =>
    match s.width.rest with
    | [] => ({s with phase := .pad},[])
    | a::as =>
      match s.raw.rest with
      | [] => ({s with phase := .bad},[])
      | x::xs =>
        ({s with raw := s.raw.advance x xs,width := s.width.advance a as,out := ⟨x::s.out.past,[]⟩},[])
  | .pad =>
    match s.padding.rest with
    | [] => ({s with phase := .padBack},[])
    | a::as => ({s with padding := s.padding.advance a as,out := ⟨false::s.out.past,[]⟩},[])
  | .padBack =>
    match s.padding.past with
    | [] => ({s with phase := .wordBack},[])
    | a::as => ({s with padding := ⟨as,a::s.padding.rest⟩},[])
  | .wordBack =>
    match s.width.past with
    | [] => ({s with phase := .start},[])
    | a::as => ({s with width := ⟨as,a::s.width.rest⟩},[])
  | .outputBack =>
    match s.out.past with
    | [] => ({s with phase := .ready},[])
    | a::as => ({s with out := ⟨as,a::s.out.rest⟩},[])
  | .ready | .bad => (s,[])

private theorem radixCopyRun (s : RadixEmitter) (bits w pre rw op tail : List Bool)
    (h : bits.length = w.length) :
    execute radixEmitTick (bits.length+1)
      {s with phase := .copy,raw := ⟨pre,bits++tail⟩,width := ⟨rw,w⟩,out := ⟨op,[]⟩} =
      ({s with phase := .pad,raw := ⟨bits.reverse++pre,tail⟩,width := ⟨w.reverse++rw,[]⟩,out := ⟨bits.reverse++op,[]⟩},[]) := by
  induction bits generalizing w pre rw op with
  | nil => cases w <;> first | rfl | simp_all
  | cons b bs ih =>
    cases w with
    | nil => simp at h
    | cons a as =>
      simp only [List.length_cons,Nat.succ_inj] at h
      rw [List.length_cons,execute.eq_2]
      simp only [List.cons_append,radixEmitTick,WordHead.advance,ih as (b::pre) (a::rw) (b::op) h,List.nil_append]
      simp [List.reverse_cons,List.append_assoc]

private theorem padRun (s : RadixEmitter) (pad pre op : List Bool) :
    execute radixEmitTick (pad.length+1)
      {s with phase := .pad,padding := ⟨pre,pad⟩,out := ⟨op,[]⟩} =
    ({s with phase := .padBack,padding := ⟨pad.reverse++pre,[]⟩,
             out := ⟨List.replicate pad.length false++op,[]⟩},[]) := by
  induction pad generalizing pre op with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [radixEmitTick,WordHead.advance,ih,List.nil_append]
    simp only [List.reverse_cons,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem padBackRun (s : RadixEmitter) (ps rs : List Bool) :
    execute radixEmitTick (ps.length+1) {s with phase := .padBack,padding := ⟨ps,rs⟩} =
      ({s with phase := .wordBack,padding := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [radixEmitTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem wordBackRun (s : RadixEmitter) (ps rs : List Bool) :
    execute radixEmitTick (ps.length+1) {s with phase := .wordBack,width := ⟨ps,rs⟩} =
      ({s with phase := .start,width := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [radixEmitTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem outBackRun (s : RadixEmitter) (ps rs : List Bool) :
    execute radixEmitTick (ps.length+1) {s with phase := .outputBack,out := ⟨ps,rs⟩} =
      ({s with phase := .ready,out := ⟨[],ps.reverse++rs⟩},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [radixEmitTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem oneEmit (bits w p pre op tail : List Bool)
    (hlen : bits.length = w.length) (hpos : 0 < w.length) :
    execute radixEmitTick (2*(w.length+p.length)+5)
      ⟨.start,⟨pre,bits++tail⟩,⟨[],w⟩,⟨[],p⟩,⟨op,[]⟩⟩ =
      (⟨.start,⟨bits.reverse++pre,tail⟩,⟨[],w⟩,⟨[],p⟩,
        ⟨(bits++List.replicate p.length false).reverse++op,[]⟩⟩,[]) := by
  let s : RadixEmitter := ⟨.start,⟨pre,bits++tail⟩,⟨[],w⟩,⟨[],p⟩,⟨op,[]⟩⟩
  let a := {s with phase := .copy}
  let b := {a with phase := .pad,raw := (⟨bits.reverse++pre,tail⟩ : WordHead),width := (⟨w.reverse,[]⟩ : WordHead), out := (⟨bits.reverse++op,[]⟩ : WordHead)}
  let c := {b with phase := .padBack,padding := (⟨p.reverse,[]⟩ : WordHead), out := (⟨List.replicate p.length false++bits.reverse++op,[]⟩ : WordHead)}
  let d := {c with phase := .wordBack,padding := (⟨[],p⟩ : WordHead)}
  have A : radixEmitTick s = (a,[]) := by cases bits <;> first | rfl | simp_all
  have B : execute radixEmitTick (bits.length+1) a = (b,[]) := by
    simpa only [s,a,b,List.append_nil] using radixCopyRun s bits w pre [] op tail hlen
  have C : execute radixEmitTick (p.length+1) b = (c,[]) := by
    simpa only [s,a,b,c,List.append_nil,List.append_assoc] using padRun b p [] (bits.reverse++op)
  have D : execute radixEmitTick (p.length+1) c = (d,[]) := by
    simpa only [c,d,List.length_reverse,List.reverse_reverse,List.append_nil] using padBackRun c p.reverse []
  have F := wordBackRun d w.reverse []
  change execute radixEmitTick _ s = _
  rw [show 2*(w.length+p.length)+5 =
    ((bits.length+1)+((p.length+1)+((p.length+1)+(w.length+1))))+1 by omega,execute.eq_2,A]
  dsimp only
  rw [execute_add,B]
  dsimp only
  rw [execute_add,C]
  dsimp only
  rw [execute_add,D]
  dsimp only
  simpa only [s,a,b,c,d,List.length_reverse,List.reverse_reverse,List.append_nil,List.nil_append,
    List.reverse_append,List.reverse_replicate,List.append_assoc] using F

/-- Specification only: concatenate each record with its width padding. -/
def radixPadded (padding : Nat) (ws : List (List Bool)) : List Bool :=
  ws.flatMap (fun bits => bits++List.replicate padding false)

private theorem emitAll (ws : List (List Bool)) (w p pre op tail : List Bool)
    (h : ∀ bits ∈ ws, bits.length = w.length) (hpos : 0 < w.length) :
    execute radixEmitTick ((2*(w.length+p.length)+5)*ws.length)
      ⟨.start,⟨pre,ws.flatten++tail⟩,⟨[],w⟩,⟨[],p⟩,⟨op,[]⟩⟩ =
      (⟨.start,⟨ws.flatten.reverse++pre,tail⟩,⟨[],w⟩,⟨[],p⟩,
        ⟨(radixPadded p.length ws).reverse++op,[]⟩⟩,[]) := by
  induction ws generalizing pre op with
  | nil => rfl
  | cons bits ws ih =>
    have H := oneEmit bits w p pre op (ws.flatten++tail) (h bits List.mem_cons_self) hpos
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm ((2*(w.length+p.length)+5)*ws.length) (2*(w.length+p.length)+5),execute_add]
    simp only [List.flatten_cons,List.append_assoc,H]
    rw [ih _ _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp [radixPadded,List.reverse_append,List.append_assoc]

private theorem radixPaddedLength (ws : List (List Bool)) (w p : Nat)
    (h : ∀ bits ∈ ws, bits.length = w) :
    (radixPadded p ws).length = (w+p)*ws.length := by
  induction ws with
  | nil => rfl
  | cons bits ws ih =>
    have Q := h bits List.mem_cons_self
    have H := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [radixPadded,List.flatMap_cons,List.length_append,List.length_replicate,List.length_cons,Nat.mul_succ]
    change bits.length+p+(radixPadded p ws).length = _
    rw [Q,H,Nat.add_comm]

/-- Initial tapes are the actual delimiter-free coefficient buffer and the
two reusable width rulers. Each right suffix is a physical input tape. -/
def radixEmitInput (raw width padding : List Bool) : RadixEmitter :=
  ⟨.start,⟨[],raw⟩,⟨[],width⟩,⟨[],padding⟩,⟨[],[]⟩⟩

/-- Exact local moves to pack and rewind one buffer. The width rulers are
returned unchanged. No per-word markers or prebuilt packed input assumed. -/
theorem radixEmitterRun (ws : List (List Bool)) (width pad : List Bool)
    (h : ∀ bits ∈ ws, bits.length = width.length) (hw : 0 < width.length) :
    execute radixEmitTick ((3*(width.length+pad.length)+5)*ws.length+2)
      (radixEmitInput ws.flatten width pad) =
      (⟨.ready,⟨ws.flatten.reverse,[]⟩,⟨[],width⟩,⟨[],pad⟩,⟨[],radixPadded pad.length ws⟩⟩,[]) := by
  have A := emitAll ws width pad [] [] [] h hw
  simp only [List.append_nil] at A
  let s : RadixEmitter :=
    ⟨.outputBack,⟨ws.flatten.reverse,[]⟩,⟨[],width⟩,⟨[],pad⟩,⟨(radixPadded pad.length ws).reverse,[]⟩⟩
  have B := outBackRun s (radixPadded pad.length ws).reverse []
  simp only [s,List.reverse_reverse,List.append_nil] at B
  rw [show (3*(width.length+pad.length)+5)*ws.length+2 =
    (2*(width.length+pad.length)+5)*ws.length+(((radixPadded pad.length ws).reverse.length+1)+1) by
      rw [List.length_reverse,radixPaddedLength ws width.length pad.length h]
      simp only [Nat.add_mul,Nat.mul_assoc]; omega,execute_add]
  unfold radixEmitInput
  rw [A]
  dsimp only
  rw [execute.eq_2]
  simp only [radixEmitTick,List.nil_append]
  exact B

end PrimeFieldTapeLedger.ReducedAddTape
