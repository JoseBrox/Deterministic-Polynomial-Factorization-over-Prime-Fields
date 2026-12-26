# Optional CSLib two-work-tape adapter

This isolated experiment is not imported by the project or run by default CI.
It adds no project dependency. Verify it with Lean 4.37.0 and Mathlib
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, exactly as in the main project.

`CSLibReciprocalAdapter.lean` puts every original Boolean tape, including
the serial input and output tapes, on a physical work-track interface.
It proves one-for-one original action matching. One actual extra no-op
transition signals live ready, so that the imported simulator can still
observe the exact represented output using its live invariant. The
imported simulator has a finite alphabet and finite head tuple at fixed
arity, and its rows for this source ignore external input and neither
move nor append through the streaming ports.

The imported `hennieStearns_recorded_prefix` starts with **pre-recorded**
balanced zones. From this start the two actual work tapes simulate the
old first-halt run and its extra ready tick within the imported
`(80*n+2)*(t+2)*(log₂(t+2)+1)` bound. The F7 theorem starts from the same
source configuration as the existing authenticated 181-bit serial
load/compute/serialize proof, and observes its exact 19-bit serial result
on the encoded track. The separate `CSLibReciprocalDrain.lean` proves
the paid physical extraction from that live ready boundary onto the
same B tape, leaving the full encoded A tape unchanged. The scan
distinguishes vacant slots from recorded false and can emit the
one or two implicit final zeros, then rewinds B and clears its
original home mark. Its bound is `zs J + outputLength + 5`.
An additional unit-head lemma bounds the final extent by the maximum
of the preloaded extent and simulator time plus one. The F7 proof
keeps the original source and simulation witnesses; the separate
nine-tick control actually emits two defaults after a lone stored
true tag. The separate `CSLibReciprocalBoot.lean` checks the
first physical boot stage: the original escaped source is scanned
once, A is cleared except for its exact folded centre, B receives
tagged mirrored tokens and a literal fence, and both heads return
once. The exact charge is `3*L+3` (546 for the original 181-bit F7
source), starting with B blank. The separate `CSLibReciprocalZone.lean`
then verifies a general blank balanced-zone allocation: through
actual flags in the previous A band (or the centre for the first
one), build a positive B ruler, lay both native halves and erase the
ruler, and return the physical heads to [first inner cell, 1]. Its
exact charge is `zs J + 7*2^J + 6`. The real F7 continuation performs
the first allocation in 14 steps on its existing mirrored board.
The allocation itself does not consume any token. The separate
`CSLibReciprocalFill.lean` checks the subsequent fill from the same
physical board, with one B approach and a monotone sequence of
simultaneous writes and erasures. It changes only the selected A
right-track inner slots and distinguishes occupied false, an unread
token and the EOF fence. EOF is checked even when it coincides
with the end of the inner half. The final A cells are the official
fold; both heads return. The charge is
`zs J + 2*spent + 3*loaded + 7`. In the original F7 first zone the
fill takes 11 additional steps; a separate 11-step short case checks
physical EOF erasure at the exact full boundary. The separate
`CSLibReciprocalBootLoop.lean` checks the single finite phase router
repeating those exact alloc/fill rows, with paid stationary crossings.
It stops on actual EOF without a level counter and bounds the repeated
stage by `54*L` after the paid mirror. All completed physical tapes
and head positions equal the native balanced recorded start for the
literal source, with B cleared; the final control is the boot return
marker, not the simulator. The original F7 wire reaches its full
eight-zone recorded layout. `CSLibReciprocalAdmission.lean` checks
all virtual source tracks and their support at the exact reached depth,
then gives one stationary physical admission tick from the completed
boot on those same tapes. It runs the original simulator rows thereafter,
with no clock change. The F7 proof uses those exact eight reached zones:
546 mirror ticks, at most 9774 more boot ticks, one admission tick, and
the stated imported simulator bound up to the live ready observation
of the original 19-bit answer. `CSLibReciprocalTwoTape.lean` puts all
five phases into one fixed finite head-row controller on A and B. It
runs from an ordinary packed word on A with B blank to the first halt
with a rewound ordinary serialized word on B, using a fixed enlarged
alphabet and no external stream actions. It uses the original drain
enter tick as the simulator-to-drain handoff, rather than charging two
separate ticks. For input length `L` the exact staged clock is
`(3*L+3+1)+(b+(1+T))+U+1` for repeated boot `b≤54*L`, admitted
original simulator time `T`, and drain time `U`. The bound on `U`
charges both the actual initial extent and the possible subsequent head
travel as `max (zs J) (T+1)+outputLength+5`. The checked F7 instance
runs continuously from the same 181-bit source to its literal 19-bit
answer at the first halt. This is the reciprocal subroutine on
authenticated prepacked input, not a proof of the preparation of
those fields or the outer factoring tariff.

`CSLibReciprocalBinary.lean` checks a literal binary refinement of
the same two physical heads, not a simulator with an extra tape. A
fixed-width symbol block has all-zero blank. One read sweep, one return
sweep, one rewrite sweep and two landing sweeps take exactly `5*W`
binary transitions per live enlarged-symbol transition, where `W`
is fixed by the alphabet (here a one-hot code with a spare bit).
The compiler transfers the actual first halt to the final microtick,
and decoding each physical block recovers the original tape symbol.
The F7 fixture carries the already block-encoded 181-bit source
through the actual full run, with B initially all blank, to binary
blocks representing the same 19-bit answer at the rewound head.
The separate `CSLibReciprocalRawBoot.lean` checks the ordinary
wire-to-block direction on those same two physical binary tapes.
It uses the original escape parser to read every cell, writes each
fixed block on the second tape, and leaves one temporary true mark on
the first for each consumed raw bit. A single return sweep erases
those marks and rewinds each written block. The input cost is exactly
`2*L*(W+1)+2`, plus one stationary admission. The controller then
exchanges the two logical addresses, not the physical tape contents.
The F7 fixture verifies the actual literal 181-bit start and exact
loader receipt, and retains the original first-halt and literal
19-bit answer witnesses with exact binary continuation at every
symbolic prefix. `CSLibReciprocalDeblock.lean` completes the raw
output direction on those two physical binary tapes. The old first
halt is redirected to a live decoder while retaining that transition's
writes and moves. The decoder reads and clears the actual output
blocks on A, records a fenced marker/data strip at B's existing
head without assuming B blank, and emits the canonical raw word on
A with its head rewound to coordinate 1. It is linear in the answer
length even when B is far from its origin: for L output bits, the
exact decoder clock is `L*(2*W+8)+W+12`, including its final halt.
The compiled F7 fixture carries the literal 181-bit input to the
ordinary 19-bit answer and proves the true first halt on the single
controller.

`CSLibReciprocalCost.lean` applies that same controller to lawful
mounted reciprocal receipts. The authenticated prepacked route
supplies the input layout, and the original arithmetic receipt
supplies its settled occupied output pair and charge. The theorem
derives the conventional source's first-halt run and its actual
serialized output; neither is an input to
`mountedRawReciprocal_of_receipt`. For literal escaped lengths
`L, r`, fixed conventional tape count `n`, fixed block width `W`,
and actual conventional source time `t`, the proved binary first-halt
bound is

```text
S = (80*n+2)*(t+2)*(log₂(t+2)+1)
2*L*(W+1)+3 + 5*W*(61*L+2*S+r+12) + r*(2*W+8)+W+12
```

The simulator and drain charges use the actual observed prefix and
its physical boot extent, without charging an extra conversion.
The existing F7 fixture also verifies this bound for the real
181-bit source and 19-bit answer.

The same files prove that the original physical escape parser accepts
only an exact ordered list of fields and that a valid literal wire
determines those fields uniquely. At any injective static address
layout the paid conventional loader reaches the exact rewound field
pairs, retains the original input history and leaves every other
work tape blank. The original controller and clock are unchanged.
`mountedRawReciprocalStatic` derives the load route at the canonical
reciprocal root: no separately supplied route proof or mounted-input
oracle is needed. The genuine F7 181-bit source checks the actual
289-step loader, including the occupied zero rulers, and a short
incomplete field is rejected by the parser. These statements verify
the escape syntax, not the arithmetic validity of arbitrary field
values.

For each mathematically valid native packet, `mountedRawReciprocalPacket`
now derives the arithmetic receipt as well. It gets the original
operand, ruler and marked-count views and the blank work/continuation
tapes from the same loaded root. It applies the existing two-product
and correction theorems once and carries the resulting actual time
and residue word to the same fixed two-binary-tape first halt. There
is no supplied intermediate execution or readback. The original F7
payload specializes this theorem at compatible fixed arity-two
wiring and recovers the literal 19-bit answer. Preparing input
fields from an external polynomial, checking mathematical validity
at runtime, and the overall factoring tariff are still separate.

The optional spread adapter works directly on the same numbered
Boolean tapes at the original Toom multiplier egress. It consumes
real count marks, copies a width-ruler slot, then uses that ruler to
append a separate occupied zero slot without advancing the narrow
word. It rewinds the counted narrow prefix, count and wide output;
the original raw high tail remains intact and unselected tapes,
including the reciprocal seed and carriers, are unchanged. The
proved bound is `m*(7*w+8)+8` original finite head steps for `m`
marked slots of width `w`, including admission and the paid
rewinds. The original F7 packed integer multiplication reaches
its actual 28-bit narrow egress, including seven occupied high
zeros, then reaches the 42-bit wide word with the original seed
preserved. This does not yet invoke the enclosing reciprocal
correction or compile the outer caller to two tapes.

## Resident convolution and reciprocal correction

`CSLibReciprocalResident` joins the original standard product, the paid spread,
and the existing reciprocal batch on a single numbered bank. The two
stationary admissions each cost one actual step. The proof of spread admission
matches every physical tape, including both carriers; the runtime carries the
existing bank unchanged across the gate.

`CSLibReciprocalResidentF7` starts with actual packed operands 646 and 262,
a supplied reciprocal seed, and already parked rulers and divisor on a fixed
larger board with initially blank result and scratch pairs. The real first
product gives 169252, including its occupied high zero block. Spread and the
two original reciprocal products/correction run on that same bank and produce
the literal width-three slots [1,0,3] (value 193) on the original residue pair.
The old small spread fixture is unchanged. This does not lower the enclosing
controller to two binary tapes, produce the seed, or establish whole factoring
or an encompassing asymptotic tariff.

The same resident router now has a conventional transition table, formed from
the original current-head row selectors and the two stationary admissions.
The old ordinary serial loader consumes seven literal fields (two operands,
the supplied reciprocal seed, the divisor, and the two rulers and count).
For F7 the 111-bit escaped input loads in 184 transitions into otherwise blank
work tapes. The full resident run and one 42-transition output drain return the
19-bit escaped residue word at first halt. Neither the raw product nor the
wide product is an input field. The first-halt receipt is accepted directly
by the existing two-binary-tape compiler, with its proved clock in the actual
source step count. The compiler runs the whole resident subroutine once; it is
not run separately at each arithmetic boundary. This does not produce or
validate arbitrary field packets or seeds, nor constitute outer factoring.

Although the wiring numbers are fixed, the resident polynomial-product
theorem is not restricted to the F7 example. With the longer prepacked operand
first and the no-carry and modulus/ruler conditions stated, the actual
multiplier's output has the ordered lifted convolution blocks, followed by
one occupied zero block. The marked spread reads only the counted prefix.
The supplied seed need only satisfy the reciprocal certificate; the source
does not supply the convolution digits, spread word, trial product, or an
arithmetic receipt. The same source steps are bounded from the actual
operand lengths and supplied fields, and one existing binary compiler
implements the complete first-halt trace with the dense field product
on its ordinary output. This does not produce the packed input or seed.

## Dense operand packing before multiplication

`CSLibDenseOperandPack` lowers the existing dense padding format to actual
numbered occupied/data tapes, using the spread stage's head-action dictionary.
A single shared payload ruler and padding ruler distinguish occupied zeros
from the actual raw EOF. Every backward scan starts with a paid left probe and
returns to the first real occupied cell, or to the original blank if empty.
For `n` records of total padded width `w`, the executed one-operand schedule
has `(3*w+7)*n+3` ticks. The two-operand router adds one stationary gate.

The F7 run begins with six occupied bits on each source pair (two three-bit
coefficients) and both permanent operand pairs blank. A single preallocated
numbered bank produces the 14-bit operands 646 and 262 (bound 119 ticks).
Both ruler pairs are restored and all nonselected physical tapes, including
the supplied seed and divisor, are preserved. This stops before multiplication
admission, input loading from the ordinary serial wire, or a compiled
two-binary-tape extension of that newly staged packer.

## Dense packer entering resident arithmetic

The packer's actual right-ready state takes one stationary multiplication-entry
gate. A static finite index selector sends the existing resident arithmetic
rows directly to the same enlarged numbered bank. It reads only the original
heads, writes their original instructions, and does not create, copy, or
restore a second bank. The exact-step projection theorem also proves that
unselected physical tapes are unchanged.

The F7 receipt starts with the actual two dense coefficient tapes, both
permanent operand locations blank, and the original supplied seed, divisor,
rulers and carriers. After the paid packer and entry gate the exact original
arithmetic executes and reaches the occupied residue word [1,0,3] (value 193)
on its original pair. The extra packer tapes are unchanged throughout
arithmetic; 120 ticks are budgeted before the old arithmetic charge. This
does not yet extend the ordinary serial input loader or the enclosing
two-binary-tape compilation to this dense-input machine.

## Ordinary dense input and first halt

The dense-input router has a conventional head-only finite transition table.
It uses the original packing plan at the two input phases and the original
arithmetic rows after their stationary admission. The whole program has
668 work tapes; its serial source and output give 670 conventional tapes.

The F7 driver consumes **nine** escaped fields, not seven: two six-bit dense
operand words, the supplied reciprocal seed, the supplied modulus, the
reduction-width ruler, count marks, output-width ruler, and the payload-width
and padding rulers. This is a 95-bit literal source and 165 paid loader
transitions. No packed operand, product, or widened block is loaded. On the
genuine original residue pair, one 42-transition drain returns the 19-bit
escaped output representing 193 at ordinary first halt.

The same complete first-halt execution is passed once to the existing
two-binary-tape compiler, with the established `rawReciprocalClock` for
670 source tapes and the measured conventional first-halt count bounded by
165 + (120 + the resident arithmetic bound) + 42. The two-tape result
does not manufacture the ordinary input fields or reciprocal seed,
generalize this fixture to all dense inputs, or assert whole factoring.

## Variable-length dense coefficient words

`mountedRawDensePackedProduct` uses that same static arity-two program for
arbitrary lawful dense operand lengths, with the longer operand first. Width
and padding rulers, the reciprocal certificate and a valid divisor are
mathematical preconditions on the literal supplied fields. The theorem does
not validate those conditions at runtime or generate those fields.

The actual initial nine-field source has length twice the sum of its physical
field lengths plus nine. It consumes three times that sum plus 36 loader
transitions. The occupied coefficient pairs are read and padded directly into the
original packed operand lanes, and the same stationary entry/runtime
arithmetic gives the actual dense residue word. A single physical output
drain and one application of the existing binary compiler prove ordinary
first halt, with the explicit source-clock and two-tape bounds. No packed
operand, product, lifted coefficient, or arithmetic execution is supplied.
The original end-to-end F7 regression is unchanged. This is a fixed-arity
subroutine; it does not manufacture field data or prove factoring.

For the same dense-input arity-two machine, let
`N = (D+E+1)(m+a)` be the occupied packed width and
`h = Nat.clog 2 (2*N+1)`. The source first-halt budget is at most
`residentDenseSourceCoefficient * 3^h`
(`residentDenseSourceClock_le_bucket`). This charges all nine supplied
fields, both packs, the three mounted multiplications, spread,
reciprocal correction and the ordinary drain. The two-binary-tape cap
is at most `residentDenseTwoTapeCoefficient W * 3^h * (h+1)`
(`residentDenseRawClock_le_bucket`), at the actual input/output lengths
and the actual conventional first-halt step count. Here `W = b+1` for
a fixed codec of width `b`; the already verified compiler is applied
once, not rerun by this bound. Equivalently, for fixed codec the cap is
`O(N^(log₂ 3) log(N+2))` on this lawful domain. This is not a
near-linear bound at arbitrary fixed Toom arity or a factoring tariff,
and does not construct or validate the supplied seed/divisor fields.

`mountedResidentOperandsAt` uses that same resident arithmetic and
numbered-tape dispatcher at each fixed chosen arity `k ≥ 2`. The
seventeen external word lanes keep their indices; a single shared
Toom loan pool, original continuation tracks and unary depth track
are numbered by `residentPackedNumber k`. The proof checks the real
alias/disjointness and blank-loan contracts, runs the original three
metered multiplications and spread/correction on that bank, and
returns the rewound original residue pair. Its paid
`residentOperandBudgetAt` uses the existing root and correction
envelopes at `k`, with the same supplied seed/divisor conditions.
The prior arity-two proof now specializes this one. This statement
starts with mounted packed operands. It does not yet generalize the
nine-field dense serial driver, give a new binary compiler tariff,
or implement factoring.

The mounted dense stage now uses `residentDenseInclusion k` at each
fixed arity. It embeds ordinary `Fin 17` addresses into `Fin 21`,
keeps the original loan, frame-code and depth addresses, and excludes
exactly the new raw/ruler pairs from the resident arithmetic rows.
`mountedResidentDenseArithmeticAt` uses that same numbered board for
the two actual dense passes, one stationary admission, and the previous
`mountedResidentOperandsAt` execution. Its charge is the combined
packing budget plus one and `residentOperandBudgetAt k`; the original
rewound residue pair, old ready-state projection, and parked new tapes
are all checked. The previous arity-two dense machine specializes this
proof. This generalizes the mounted calculation, not the nine-field
serial loader/drain or the complete binary path to arbitrary arity.

`mountedRawDensePackedProductAt` generalizes the same literal nine-field
input and output machine to each chosen fixed arity `k ≥ 2`. The loader
routes the nine fields to the original ordinary addresses, and the
drain reads the original rewound result pair at lane 14.
`mountedResidentDenseSourceAt` verifies the complete conventional first
halt, at most `residentDenseSourceClockAt k` on lawful dense polynomial
inputs. For unescaped input size `S` and `n = D+E+1` output coefficients,
the wire lengths are `2*S+9` and `2*o*n+1`; loader charge is `3*S+36`
and output drain charge is `4*o*n+6`. The original verified compiler
consumes that one first-halt run and yields the same answer on two
binary tapes under `rawReciprocalClock (residentDenseTapeCount k+2)
(b+1) (2*S+9) (2*o*n+1) t` for the supplied fixed codec of width `b`
and the actual conventional step count `t`. No packed operands or raw
products are input fields. This is the explicit finite clock,
not a new asymptotic normalization or a whole factoring tariff.

For any fixed chosen arity `k ≥ 2`, put `N=(D+E+1)(m+a)` and
`h=Nat.clog k (2*N+1)`. The conventional cap is bounded by
`residentDenseSourceCoefficientAt k * (2*k-1)^h`, charging the actual
three roots and every dense packing, spreading, correction, loader and
drain stage. The corresponding two-binary-tape cap is bounded by
`residentDenseTwoTapeCoefficientAt k W * (2*k-1)^h * (h+1)` on the same
first-halt witness. The compiler logarithm uses only the fixed constant
`Nat.clog 2 (2*k-1)` per bucket level; the arity-two bounds specialize
the same proofs.

`residentDenseRawClock_uniform_epsilon` checks the local consequence:
for every real `ε > 0` there is one chosen arity before any of the input
lengths or contents are selected, with a constant for each fixed codec
width `W`, for which the proved binary cap is at most that constant
times `(2*N+1)^(1+ε)`. The choice gives the Toom exponent margin
`1+ε/2` and absorbs the one compiler logarithm in the remaining
`ε/2`. This is a bound for the verified dense product with the stated
width conditions and supplied seed/divisor ceilings, not for producing
these fields, calling the product from other machines, or full factoring.

`CSLibReciprocalSeedDivider` lowers the existing variable-divisor
`ConductorRemainderTape.Quotient.drive` to fourteen statically numbered
Boolean tapes. The two input tracks, eight fixed work-column tracks
and two quotient pairs retain their exact cursors; only the scanned
head tuple and finite carry/borrow mode drive each row. The same-step
and same-clock theorems apply on accepted executions, not to an arbitrary
malformed left boundary. From authenticated prepared divisor and
fixed-power dividend words, the original driven steps reach the
standard halting state at budget `(w+1)*(2*n+3)+1` for an `n`-bit
divisor and width-`w` seed. The two quotient cursors have the seed
digits followed by one occupied high zero on the left. The literal
`w=7,p=7` check reaches the width-seven word for `18` after 89
steps, with all eight quotient cells occupied. This does not yet
prepare the dividend or divisor from a serial input, reverse and
rewind the seed into the resident pair, or charge any such preparation
to the dense multiplication theorem.

`CSLibReciprocalSeedTransfer` is the optional physical handoff from the
actual prepared divider to an initially blank resident seed pair. The
width ruler is scanned by occupancy, so occupied zero marks count.
In exactly `2*w+3` additional rows it copies the low word and restores
the selected quotient pair and ruler to their original cursors; the
guard zero stays in the source and every outside tape is unchanged.
The fixed common-board check uses the original dense numbering for
pairs 1 (seed), 4 (ruler), and 7 (divisor): 128 divided by 7 reaches
pair 1 with seven occupied bits for 18 after 89+17 actual rows.
This does not prepare the divider's input or admit a multiplication.

Its zero-seed-input route uses the original paid loader with eight
fields and one fixed expanded bank. A shared physical scan writes
the literal MSB dividend and the tagged divisor columns on the
existing divider tracks; each scan rewinds its resident input.
For the 80-bit \(\mathbf F_7\) wire, the staged run charges 140 loader
rows, 17 numerator rows, 11 divisor rows, 89 divider rows, 17 transfer
rows, and one admission to the original dense core. The seven occupied
seed bits are produced from the loaded divisor and ruler, not supplied
in the wire. The preparation/seed cost stays separate from the
dense multiplication bound; this receipt ends at dense admission,
not full seeded factoring or binary compilation.

The F7 seed-free conventional source program now runs those phases in
one execution on the common numbered bank. It charges one stationary
row at each new authenticated preparation switch. Its first-halt
receipt starts at the same literal 80-bit eight-field wire, reaches
the original dense arithmetic with the exact generated seed, and
drains the actual 19-bit ordinary wire for residues represented by
193. The measured source bound is `140+18+12+107+B+42`, with `B` the
unchanged F7 dense arithmetic budget (including its packers). There
is no second seed run or dense arithmetic; no seed-free binary
compiler or public factoring bound is asserted here.

The seed prefix also has a generic reached-bank admission receipt.
For an authenticated occupied width ruler and divisor on the
existing numbered lanes, the physically prepared divider is the
original canonical start, and the original divider's first done
index is bounded without assuming it equals the powered-run cap.
The same shared phase router reaches the chosen dense entry and
proves an exact image of the original resident bank with only its
seed pair changed. For measured ruler length `w` and divisor length
`d`, the separate fresh allowance is
`cost d (w+1) + 4*w + 2*d + 12 <= 16*(w+1)*(d+1)`, including both
prep switches and the dense admission. This proof assumes the
authenticated occupied inputs and initially blank auxiliary/seed
tracks. It ends at dense admission: no new literal loader domain,
ordinary output proof beyond F7, binary compilation, or factoring
tariff is asserted.

The conventional seed-free source now has an all-input correctness
receipt for every fixed supported arity and the authenticated dense
eight-field format. It shares the same proved dense arithmetic
receipt as the nine-field driver; neither a seed nor a product
appears in the ordinary input. The first halt returns the actual
serialized dense residue word. Its source cap subtracts only the
old seed field's loader charge `3*w+4` from the nine-field cap
(instantiated at the actual width-`w` seed), then adds the separate
fresh allowance `residentFreshSeedRows w d`. The receipt assumes
the stated coefficient, divisor, and ruler relationships; it
does not validate malformed packets, compile the seed-free program
to binary tapes, or claim a near-linear fresh-seed or factoring cost.

For each fixed arity and fixed codec, `mountedRawSeedFreeDensePackedProductAt`
compiles that same valid conventional source once to the existing
two-total-binary-tape first-halt result. Its codec alphabet is
`DrainSymbol (14+residentDenseTapeCount k+2)`; physical block width is
a machine constant independent of all input widths. With `A` the old
seeded numeric source cap and `S` the fresh seed allowance, the checked
comparison is 32 times the old numeric binary clock at `A`, plus
`40*W*(80*q+2)*(S+2)*(log₂(S+2)+1)`, where `q` is the new fixed
conventional tape count and `W` is the physical block width. Thus the
old dense bucket proof is reused, and the fresh setup remains a
separate term, not a near-linear fresh seed or a factoring tariff.
The supplied-seed nine-field entry remains distinct.

The optional `CSLibDenseMACPrefix` is a source-side continuation before
serialization. Its fixed 678-tape fixture uses the existing F7 mounted dense
product, with a preallocated old addend (6), an exact three-bit modulus,
and three blank pairs. The actual original product residue pair 14 is
read directly. One paid admission and sixteen actual reduced-addition
and rewind rows produce the first coefficient (1+6=0) in
(mathbf F_7) as three occupied bits. The entire old product and the
addend and modulus cursors are restored. The sum and difference strips
are not cleared. This does not implement a register bank, coefficient
iteration, monic remainder, or a compiled factoring pipeline.

`mountedDenseMACCoefficient` gives the generic charged continuation: on
already occupied equal-width coefficient windows and an equally wide
modulus, the same finite adder returns the exact reduced sum after at
most (4n+4) source rows, with all three readers restored. Any unread
product and addend suffixes and all unrelated mounted pairs stay intact.
The selected output is rewound. Both measured strips are still occupied
at their right ends; the theorem does not pay for clearing or repeated
coefficient scheduling. The existing F7 continuation uses this receipt.

The optional same-bank join also reuses the dirty sum/difference strips
as occupied width rulers: one probe, one erase-and-advance row per bit,
and one recenter row. The original product, addend and output heads
advance by precisely the measured width, with their contents and unread
suffixes intact. The original modulus stays parked. The F7 continuation
parks both addend coefficients [6,4] from startup, reuses the original
product [1,0,3] and first output zero, and runs all three scan rows of
the original adder on coefficient two, reaching sum/difference strips
4 and 5 while the third coefficient stays unread. The two ready-only
admission gates are separately charged. No second emission, loop over
coefficients, register routing or factoring claim is made here.

The same continuation can finish an already scanned coefficient even
when the two inputs and output have nonempty occupied histories.
The parked modulus, not the older input bits, controls the return to
the current coefficient start. Selection and append take at most
2n+2 rows for width n, without traversing earlier output. If requested,
the original whole-output rewind takes another n+ell+2 rows when the
older output has ell bits. The verified F7 continuation performs eight
rows for each phase: it retains its first occupied zero, appends the
second coefficient 4, and rewinds the resulting six occupied bits
(value 32). The third product coefficient stays unread. This is not
a polynomial loop, a register ABI, or polynomial remainder.

### Counted resident dense MAC

`denseMACFold` consumes an actual occupied-true count mark for each
coefficient; a blank count ends the loop and an occupied false refuses.
It reuses the scalar adder and paid scratch-clear, leaving the output
at its right blank between coefficients. The old input windows advance
without rewriting their bits. `mountedDenseMACFoldAll` proves the
first halt for any authenticated finite sequence of matching occupied
records. It assumes the already-parked count, the exact n-bit modulus
at its origin, and the two literal inputs with values below that
modulus in every record. It derives the wipe certificate from the
existing scan columns and charges at most `M*(4*n+7)+oldPast+M*n+2`
rows including one whole-output rewind. The output is fixed-width
little-endian reduced records, retaining all occupied zero records,
earlier output and untouched input suffixes.

The existing dense correction witness also retains its spent count
on original lane 6 through the residue-only egress on lane 14.
`mountedDenseMACRestoreCount` reuses the original physical count
rewind rows plus one stationary gate into the MAC chooser, in at
most `M+3` rows after admission, with no other tape modified. The
actual F7 fixture uses the same 678-track board from startup, not
an extra count pair. One admission and the count rewind add at most
7 rows. The actual `[1,0,3]` and startup addend `[6,4,4]` give the
nine occupied bits for `[0,4,0]` within 75 rows beyond the product,
using the independent, already parked three-bit modulus. Raw count
preparation, deriving the addend alignment, trimming, remainder and
production register routing are not proved here.

### Raw MAC records to the packed tail fence

`denseMACFrame` uses the original MAC result, its exact-width modulus
pair as a read-only ruler (restored), and its already erased first
strip as the new packed destination. No tape or physical sentinel is
added. The spare two-bit code `01` represents a separator; blank is
`00`, and data zero and one are `10` and `11`. The separator row
pays the ruler's left probe. A one-cell offset during ruler return
matches the original reference framing prefix without lookahead.
`mountedDenseMACFrameTail` reuses that reference prefix, and stops on
the actual right blank in `(2*n+4)*M+1` rows for M complete records.
It neither rewinds the framed tape nor executes a trim. The F7 source
fixture admits framing in one more row and has all 15 packed cells
for `[0,4,0]`, including three separators and the high zero record, on
the same 678-track board. The actual input record capacity, not its
trimmed degree, determines the number of framed rows.

### Right-blank packed tail trim

`denseMACTail` realizes the original `PublicRemainderDecision.tailTick`
on the two packed tracks. One left probe enters directly from
framing's right blank. In the predecessor-reading phases the physical
head is one cell left of the reference head; the replay and erase
retags and the done row account for that offset at the original clock.
Only confirmed whole terminal zero records are physically erased.
`mountedDenseMACTailKeep` and `mountedDenseMACTailZero` reuse the
existing reference costs and certificates, preserving all other tapes.
The zero branch stops on a truly blank pair; a retained row is returned
with its original first cell under the head. Input shape is authenticated
as complete padded records, not inferred from arbitrary malformed cells.

The actual F7 source fixture takes one paid probe/admission and at
most 29 original tail rows on the same board. The actual framed
`[0,4,0]` becomes `[0,4]`, preserving the low occupied zero. No width
ruler, new lane or initial seek is needed. Divisor admission, compare,
scaling or polynomial remainder are not part of this subroutine.

### Simultaneous packed comparison

The mounted comparison takes two authenticated canonical coefficient
rows already on four selected tracks of the resident board. It reads
their existing occupied cells, scans the common prefix, and rewinds both
heads together. The turn row and halt row pay for the one-cell rewind
offset, so the exact clock is twice (one plus the shorter encoded
length). Both heads return to the original first cells, the whole board
is unchanged, and the shorter branch is exactly strict inequality of
the represented polynomial degrees. Equal degree continues cancellation.

This is the physical comparison only. In particular it does not install
or normalize a polynomial divisor, certify a monic leading coefficient,
or execute a division/cancellation cycle.

### Raw monic divisor to comparison on the same board

When the native divisor is already mounted in raw coefficient form
with literal final coefficient one, the machine frames it, rewinds the
new packed row, and compares it with the parked canonical dividend.
The framer uses the existing ruler. Both routing moves are paid, and
the comparator returns at the original first cells with its degree tag.
Its bound adds the existing framing and rewind clocks to the physical
comparison clock. No divisor normalization, new bit-width pass, or
polynomial cancellation is asserted here.

### Physical high-suffix alignment

After a not-smaller comparison, the same four packed tracks independently
seek their actual right blanks and then step backward together until the
divisor reaches its first occupied cell. The two phase changes account
for reading at a physical predecessor. The divisor head returns to its
first cell; the target head points to the start of the corresponding high
coefficient suffix. Canonical equal-width coefficient packets ensure that
this offset is a record boundary. Unselected tape addresses are unchanged.

The verified payment is the reference alignment clock. No leading scalar
capture, arithmetic, quotient write, or remainder-loop result is claimed.

### Physical leading-word capture

From the target's original first packed cell and a blank scratch pair,
the capture seeks the real right blank and pays for the predecessor
probe at the final separator. It copies that coefficient in reverse
traversal order while also writing scratch to the left. One paid right
motion leaves the scratch word in the original little-endian order,
including occupied zero bits. The target is physically restored to its
original first cell and all unselected tapes stay unchanged.

The exact cost charges the forward scan, separator probe, backward
copy, and real left-fence rewind. Apply this before suffix alignment:
restoring the original first cell is not a free reset to an already
aligned nonempty prefix. The canonical corollary reads the actual
leading coefficient's bits, not a separately mounted numerical answer.
No scalar arithmetic, cancellation, or all-input tariff is claimed.

### Paid capture followed by high-suffix alignment

The leading-coefficient capture and suffix alignment now run as one
resident computation. The initial target is one canonical coefficient
row at its original first cell. During capture the original divisor
stays parked. At the capture halt the machine pays one no-write routing
row, then alignment starts on those same target and divisor tracks.
During alignment the actual captured leading scratch word stays parked.
The target arrives at the exact high suffix and the divisor at its first
cell. The charge is the capture clock plus one plus the alignment clock,
with no copied board or uncharged reset.

This establishes the tape ingress for cancellation, not modular
scaling, subtraction, or the end-to-end factoring bit bound.

The captured leading coefficient can now be negated after alignment on the
same board. On the occupied nonzero register, a low-to-high borrow scan
writes the canonical bits of `p - a` in place, using the existing modulus
pair as a read-only ruler. Its two passes and two boundary rows cost
`2 * (mountedWidth p + 1)` transitions, plus one paid routing row after
alignment. Both polynomial head pairs keep their exact aligned positions,
and the modulus returns to its first occupied cell. This furnishes the
scalar for a monic cancellation using addition of a signed product; it
does not yet mount or perform that product or its coefficient updates.


An actual packed suffix can now be copied to the raw-width interface
without treating the suffix start as a left fence. Each data cell becomes
one occupied raw bit (including padding and zero coefficients), and each
separator creates one true unary-count mark. To restore the original
source head, the reverse pass follows the source cells and moves back the
lane written by each cell; both fresh left blanks identify the exact
start of the copied suffix. Source, output, and count heads all return
to their first cells in two passes and two boundary rows. This proves
paid preparation of the raw suffix and count, not a call to multiplication
or a cancellation update.


The mounted modulus now provides both of the dense packer's disjoint
occupied width rulers. One pass over its actual occupied cells writes
zero bits on both blank ruler pairs in parallel. The return pass puts
the modulus and the two new rulers at their respective first cells.
It costs at most two passes and two boundary rows and leaves all other
tapes parked. The two ruler words are not additional cold-boot input.
This provides paid ruler preparation, not the subsequent packed
multiplication.


Both dense packing passes and the stationary computation-entry row
now admit an already-live tape bank, not only the initial field-loading
image. The carrier supplies exactly the two raw operands, the existing
width and padding rulers, and two blank destinations on the designated
physical pairs. The packed operands are written on that same bank;
all unselected lanes keep their original values. The previous cold
entry is the same theorem applied to its initial six word views.
This reaches the supplied computation phase but does not execute it.

The modulus-to-ruler controller can also precede that live entry gate.
An independently charged routing row passes the actual ruler tapes to
the existing packer without reloading either raw operand or either
ruler. The computation phase is reached with the exact two packed
words from that execution.


An actual packed divisor can supply the longer raw operand without a
second copy at multiplication entry. The deblocker writes its coefficient
bits to the designated input pair and one occupied mark per separator to
the arithmetic count pair. On the same board the charged ruler and packing
passes consume the actual raw operand and existing scalar register. The
count stays at its first mark on entry to the computation phase. This
starts no multiplication or cancellation.


A live modulus tape can also produce a single ruler of twice its width
for the scalar-product radix. Each occupied source cell physically
writes two occupied zero cells in the fresh pair. It charges two
forward and two return transitions per source cell, plus the two
boundary transitions. The modulus and the new ruler are back at their
first cells; unrelated tapes are not touched. This does not yet begin
or verify the subsequent reciprocal calculation.


The double-width ruler now feeds the existing physical reciprocal seed
division directly. The actual modulus and newly written ruler stay on
the resident tape bank. With the designated scratch pairs blank, the
controller writes the seed for the doubled radix, proves the reciprocal
certificate, and transfers control to the supplied resident computation.
Neither the ruler nor the seed is an input field to this joined path.
It has not executed the supplied multiplication or cancellation.


The mounted arithmetic suffix now has a live packed-entry theorem. It
runs the original fixed machine's multiplication and residue reduction
on the exact supplied board, preserving the unselected tapes and
returning the literal coefficient-product word with its existing bound.
The theorem still requires the authenticated ready view, including the
prepared reciprocal, width, modulus and count registers. The older
complete cold-entry theorem proves that view via its packing passes and
uses this same arithmetic suffix, rather than a second arithmetic proof.


For a nonempty dense row and one scalar, the live product theorem now
discharges the packing degree, radix separation, and reciprocal size
conditions from the field modulus and the coefficient list. Starting
from the actual authenticated packed-ready board, the original finite
machine returns the full pointwise scalar product as occupied width-w
records, including zeros. The ready view is still a hypothesis and
the output has not yet been consumed by the cancellation controller.


The divisor-entry controller is now lifted to a larger physical board.
The original packed divisor is explicitly outside the arithmetic core's
selected lanes. Deblocking writes its raw operand and true count into
the designated core pairs, and the original source is restored even
when it has an earlier packed prefix. The arithmetic entry preserves
that source and every other ambient tape untouched by both controllers.
The core address map is static; no alternate initial bank is created.


Width preparation is now a single controller for a fixed number of
destination rulers. The zero data cells on every requested pair are
physically occupied, with one simultaneous write per modulus cell;
the modulus and all destinations return to their first cells. The old
two-destination interface is the specialization of this proof. A third
output-width ruler can be issued in the same two passes, without a
second modulus scan. This does not execute the product.


The live packing gate now uses the same fixed-width fanout proof.
With three destinations, it places the two packer rulers and the
arithmetic output-width ruler in their real resident pairs (lanes
19, 20, and 9). The packer leaves that new output ruler and the
original modulus at lane 7 intact when computation is entered.
The old two-ruler entry is still the specialization of the shared
proof. This does not execute the product or cancel a polynomial.


The measured dense fold now has a field-coefficient entry theorem. It
takes two already occupied canonical streams and an actual mounted true
count, runs the original finite controller, and outputs the canonical
pointwise sum without dropping high zero records. This can consume a
mounted scalar-product stream, but does not yet compose its producer or
acquire the target addend and count.


The packed-addend path now feeds its own deblocked coefficients and
unary count directly into the measured field-addition fold. The same
execution preserves the original packed suffix and uses the existing
product in place. The budget includes both scans, the routing step and
the fold. The scalar-product producer and the final trim/writeback are
not part of this join.

Field-fold results already have the full padded coefficient width.
The exact-width framing mode keeps the framer's copying, separator and
ruler rows but suppresses another high zero at the ruler fence. Using
the same physical result, modulus and erased strip, it reaches the
right blank of the original padded coefficient encoding without
changing its width. Trimming and replacing the target remain separate.

From an aligned packed target and an already mounted scalar-product
stream, one finite run now deblocks the target, consumes its count in
the field fold, and reframes the sums into the canonical packed width.
The original source and modulus are preserved. The clock includes both
routing rows and the exact-width framing pass; multiplication, trimming
and replacing the target are still outside this fragment.

The existing paid left-probe and physical tail run now accept an
observed canonical framing halt. The same packed pair erases highest
zero records and either rewinds the nonzero retained prefix or halts
at the blank encoding for an all-zero stream. The original F7 trace
uses the shared route rather than maintaining a second implementation.

One measured run now discovers and trims the high zero suffix after
actual target decoding, addition and exact-width packing. The proof
splits the possible sum lists, not the machine's input contract. A
nonempty output is canonical, and blank is retained as the physical
zero, with both denoting the same polynomial as the untrimmed sums.
The original target survives; multiplication and writeback remain
outside this fragment.

An exact-width packed result at its right blank now rewinds on its
own pair and copies over the aligned original suffix in one forward
pass. It checks both right fences simultaneously, preserves the lower
prefix and leaves the full modified target at its right blank, so a
later trim can cross the alignment boundary if needed.

The measured addition and exact-width packing run now feeds the
actual in-place suffix replacement, selecting the existing original
target and freshly packed result pairs from the certified layout.
The full modified target reaches its right blank; an all-zero new
suffix does not discard the old lower prefix.

The canonical tail proof is shared between the standalone suffix and
the updated original target. After the measured rewrite of the high
suffix, the existing paid probe and trimmer act on the original pair.
The output can trim past the former alignment point when the new high
suffix is zero. It denotes the same polynomial as the concatenation
of the retained low prefix and the field sums.

For a canonical target with positive degree and an aligned monic
divisor, if the existing product stream uses the negative target
leading coefficient, the measured overwrite and trim return exactly
the Euclidean update: its degree drops and its normalized GCD is
unchanged. This does not select or compute the product. A measured F7
example independently checks trimming across the former alignment
point: adding the staged [4,5] to [3,2] yields [0,0], and the original
target returns exactly [0,4], not [0,4,0] or blank.

The monic update now executes the scalar multiplication on the actual
live arithmetic bank and waits for its recognized residue-ready halt.
The result on the original arithmetic output pair is consumed in
place, with no second loading of coefficients. Target, modulus and
workspace are kept on their authenticated parked pairs. The theorem
starts after preparing the two packed operands and the arithmetic
view; it does not select the scalar or produce the seed.

The measured three-ruler width fanout and operand packer now authenticate
the exact entry view of the existing arithmetic kernel. The input modulus
survives; the output-width ruler and two packed operands are read from the
actual returned board. Only untouched projected lanes require agreement
with the caller's entry data. This does not acquire the seed or select the
scalar and does not by itself run cancellation.

The mounted raw divisor and supplied negative leading coefficient can now
pass through width fanout, packing, scalar multiplication, suffix mutation
and canonical trim in one measured execution. The packing boundary adds
one stationary control row; the original target and fold workspace remain
on the same tapes. The result gives strict degree decrease and normalized
GCD preservation. Scalar and seed acquisition and the full division loop
are still separate.

The cancellation endpoint now uses the fixed three-ruler board. Its
addresses and noninterference with packed operands follow from the
four role indices. Neither the caller nor another proof stage
supplies width-layout equations or a separate parking proof.

The existing capture, alignment and negation run now reports the exact
suffix length and reconstruction of the original coefficient list. Its
captured scalar is the leading coefficient of that same polynomial, and
all tapes outside the three selected layouts remain unchanged. The proof
does not rerun capture or reinterpret the target.

The captured negative leading coefficient now enters the very same
arithmetic lane used by the packer. One measured run captures, aligns,
negates, packs, multiplies and cancels, with strict degree decrease and normalized
GCD laws for the original target. The raw divisor and seed remain mounted
inputs. The paid first-halt composition proof is shared between entries.

The captured cancellation first-halt witness now carries the fixed-arity
recursion-bucket bound as well as the exact stage budget. All controller
rows for capture, alignment, pack, arithmetic, mutation and trim are
included, and each positive exponent slack admits one input-independent
arity. This is a source-row tariff for one step, not a bound for a
two-tape compilation or an iteration of Euclidean division.

A fixed capture and cancellation board separates the original arithmetic
core from sixteen outer tapes. Its literal addresses tie the captured
scalar to the arithmetic scalar pair, the aligned target to the fold
target, and the product to the existing multiplication output. The
cross-stage parking facts follow from role separation, not caller claims.

The measured captured cancellation is instantiated on the fixed board.
The run requires only the actual mounted words and blank workspace;
layout and noninterference are derived from fixed addresses. The result
still concerns a single Euclidean update, not the repeated division
loop or the serialization of this board from a binary input.

The existing paid loader now mounts the four literal Boolean tracks
of the packed target and divisor directly on the fixed align board.
Separate occupancy tracks leave the arithmetic lanes and other inputs
unchanged. For L packed cells across the two inputs, the wire has
4L+4 bits and the measured loading route has 6L+16 rows. The raw
divisor, reciprocal seed, and other mounted data are still separate.

The source now reads the four escaped target and divisor tracks and
continues into the fixed captured cancellation on that same board.
The raw divisor and reciprocal seed remain mounted and do not move
during loading. The first halt leaves the updated polynomial on the
original target pair; the measured budget adds exactly the four-field
loader allowance to the existing cancellation allowance. No output
serializer, two-tape compilation or repeated division is claimed.

A read-only output pass serializes the actual two-track packed result
to escaped bits on a separate pair. Four rows per packed cell and
one delimiter row are charged, including the empty result case.
The source and output heads finish at their right boundaries; rewind
and the combined wire-to-wire controller are proved separately.

The emitted escaped output pair now rewinds to its first occupied cell.
The rewind uses the occupied tape, not the data bits, so it handles
the false delimiter and the empty packed result. The combined pass
charges at most 8L+5 source rows and leaves its target unchanged after
the read pass. It is not yet attached to the whole cancellation run.

The actual literal-cancellation first-halt receipt now admits a single
measured continuation to escaped output. Two fixed additional tapes
receive the serialized result at its first cell; the output reads the
original target pair, including the empty terminal branch. The source
and output clocks add with one paid handoff. This does not yet load the
separately mounted arithmetic inputs from one wire or compile to two tapes.

The public measured receipt now joins literal packed input to ordinary
escaped output at the first cell, without a caller-supplied halt receipt.
The same run certifies degree decrease, normalized GCD preservation and
output on the original target tracks. The source clock includes output.
The other arithmetic inputs remain mounted; no two-tape bound is claimed.

The existing paid sequential loader now has a single proof for any
fixed ordered field layout. It starts with blank work tapes, installs
each word exactly once, and can leave an unread suffix at the same
source head. No preinstalled bank or mathematical field selector is
used by the runtime. Arithmetic-specific placement is separate.

The measured literal load, cancellation and output pass now admits
previously consumed bits on the same input tape. Only the next four
fields are read; the source history survives in the observed cancellation
halt. The empty-history case is unchanged. This allows a paid arithmetic
preload to hand off at the actual source head, without rewinding or copying.

The literal cancellation pass's mounted arithmetic data now reduces to
six explicitly addressed words and blank workspace. The proof checks
the actual projected arithmetic entry, including blank recursive
carriers and the four fields that the earlier phase overwrites. It does
not install those words at runtime; the paid loader provides that step.

The six arithmetic words now have a measured literal preload from
blank work tapes. It writes their fixed pairs directly and leaves the
next part of the ordinary wire at the same head. Both future output
tapes stay blank. The preload does not compute the reciprocal seed or
deblock the supplied raw divisor.

The measured monic-cancellation source now starts with one ordinary
escaped wire and otherwise blank work tapes. It loads the six arithmetic
fields and the four packed polynomial tracks at the same input head,
then captures, cancels and emits the result at its first bit. The finite
controller's entry is independent of the polynomial. All source rows
are charged, including the handoff. The reciprocal seed and raw divisor
are supplied fields; neither general division nor two-tape compilation
is claimed here.

Completed ordinary boot now admits the actual fixed one-wire source
to the existing two-work-tape simulator at its selected depth. The
proof checks the input tape, blank work tapes, initial heads, paid
control handoff, same source first halt, simulator clock and the exact
recorded output bits. This is the simulator's ready observation, not
yet a two-binary-tape first halt with ordinary output.

The existing paid mirror, boot and physical drain now accept a fixed
ordinary source with arbitrary virtual input and output tracks. The
serial computation includes the actual admitted simulator run and the
drain of its observed output. It proves the first halt with the exact
escaped answer, before binary blocking and deblocking.

For a fixed finite-symbol codec, one monic cancellation now runs from
the ten literal fields to the ordinary escaped remainder on two binary
work tapes. The proof uses the actual original first halt, charges the
paid raw boot, block simulation and deblock drain, and preserves degree
decrease and normalized GCD. The raw divisor and reciprocal seed remain
supplied fields. This is not a bound for full Euclidean division or factoring.

The ten-field input, escaped result and measured source clock fit
one fixed-arity recursion bucket for monic cancellation. This counts
blocking, boot, simulation and deblocking through the exact binary
tariff, adding one logarithmic factor; the coefficient is independent
of both polynomials. The all-input factorization tariff is unchanged.

For every positive exponent slack, one fixed arity and standard
binary codec apply before the input is chosen. The actual first-halt
cost on two binary work tapes is bounded by a constant times
(4 * mounted width * target coefficient count + 1)^(1+slack).
The exact same run gives the escaped result, degree decrease and
normalized GCD equality. Raw divisor coefficients and seed remain
supplied data; repeated Euclidean division and factoring are separate.

The mounted monic cut retains the original packed divisor at its first
cell. Its nonblank trimmed result can enter the existing resident degree
comparator in one paid stationary row, before any serialization. The
comparator returns both original heads and leaves the rest of the board
unchanged. This does not reset raw arithmetic operands, certify seed
reuse, or run a second cancellation.

`CSLibDenseColdFirstRelay.lean` implements the first cold handoff from the
actual dense product to the existing second loader. The F7 certificate
checks 328 live relay steps on one uninterrupted run, exact input on the
second engine, and an untouched third engine. It does not claim a full
polynomial remainder, a general relay clock, or a driver bound.

The F7 second handoff reuses the same startup board: after the original
second loader, product, and drain, 547 live rows put the exact nine-field
wire on the third loader. The controller discards the actual nonzero
third coefficient of the reversed product, retains the original dividend
and divisor, and stops before the third loader runs. The 547-row proof
uses 35 kernel-checked segments of the unchanged controller. It does not
claim a full polynomial remainder or an asymptotic driver bound.

The F7 example now reaches the first actual halt of all three product calls
and the paid final remainder writer on one board. The returned packed coefficients
are [4,0,6], the monic remainder of the original product, and the original divisor
[1,2,3,1] remains on its original tapes. The return uses 279 live rows plus the C2
dispatch step. This is one concrete fixed-modulus call, not a repeated DDF driver
or a general bit-cost bound.

The first cold handoff now has a width- and block-count-parametric machine
proof. From the actual first product exit with its admitted packed inputs, it
runs the original decoder, coefficient relay, eight loan fields, and marked
rewind. It leaves the exact nine-field packet on the second loader, the
dividend at the specified retained cursor, all loan heads restored, and every
other second-engine tape unchanged. The bound counts only actual live rows;
the statement stops before the second loader runs.

The second cold handoff also has a width- and block-count-parametric
proof on the original machine. It clears the original marker, decodes the
actual second product once, scans the admitted low records without changing the
high tail, restores the divisor and loans, and issues the exact next packet.
The divisor and dividend are retained, the output marker is rewound, and
all other third-engine tapes are unchanged. The theorem charges each live
row and stops before the third loader runs.

The full fixed-monic modular product now has one uniform machine theorem
from the supplied mounted startup to the first actual halt. It derives both
intermediate packets, runs the three products and the paid final return once,
and proves that the physical output encodes the monic remainder. The output
is empty exactly for zero, otherwise canonical, and the original divisor
is retained. This single-call theorem assumes the initially mounted
reciprocals and rulers and the polynomial inverse relation. It does not
construct them, recycle the work tapes, or bound the full factoring driver.

## Independent check

Use an isolated checkout of
[CSLib Frontier v4.37.0](https://github.com/cslib-community/cslib-frontier/tree/f0eaf35eb76b91b54f5f62da8358e3f423a724d5),
commit `f0eaf35eb76b91b54f5f62da8358e3f423a724d5`, tree
`a952dc757c02212ee01f5d2bd991604eefb1843e`. Its manifest pins
[CSLib](https://github.com/leanprover/cslib/tree/563b555c8d96cd552e9943adf7bf560801c12603)
`563b555c8d96cd552e9943adf7bf560801c12603`, tree
`e9b5ee9b17de4afe299d512d60df7c42951cdd35`, and the same Mathlib.
Both upstream repositories are Apache-2.0 licensed. The small
`frontier-explicit-depth.patch` adds a theorem in Bolton Bailey's
Apache-2.0 `Correct.lean` by reusing its original private prefix engine.
It does not replace the existential result or add any assumption. No
full upstream file is vendored; the optional patch is only for a local
verification copy of the exact above release.

With this experiment's folder saved in `$EXPERIMENT`, run in the
independent Frontier checkout:

```sh
f=CslibFrontier/Computability/Machines/Turing/MultiTape/HennieStearns/Correct.lean
printf '%s  %s\n' 05e0865bc2f8be793e53ac8ae171f1f7a1584dc7bb663dba57909ee6e0486c71 "$f" | sha256sum -c
git apply --unidiff-zero --whitespace=error-all "$EXPERIMENT/frontier-explicit-depth.patch"
printf '%s  %s\n' cb3560d3cd9c8f03e6fb70477c40c7cf31ab4ad3ae49a03657e5525552445fe5 "$f" | sha256sum -c
lake build CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Correct
```

Use the **patched** `Correct` artifacts and those of
CSLib on the import path along with the exact current project artifacts
for `FactorizationAlgebra.MountedToomFixedSchedule` and
`MountedReciprocalBatchTrialSmoke`. In an isolated output directory with
these Lean sources, prepend the directory to `LEAN_PATH`, then run:

```sh
lean -DwarningAsError=true -o CSLibReciprocalAdapter.olean CSLibReciprocalAdapter.lean
lean -DwarningAsError=true -o CSLibReciprocalAdapterF7.olean CSLibReciprocalAdapterF7.lean
lean -DwarningAsError=true -o CSLibReciprocalDrain.olean CSLibReciprocalDrain.lean
lean -DwarningAsError=true -o CSLibReciprocalDrainF7.olean CSLibReciprocalDrainF7.lean
lean -DwarningAsError=true -o CSLibReciprocalBoot.olean CSLibReciprocalBoot.lean
lean -DwarningAsError=true -o CSLibReciprocalBootF7.olean CSLibReciprocalBootF7.lean
lean -DwarningAsError=true -o CSLibReciprocalZone.olean CSLibReciprocalZone.lean
lean -DwarningAsError=true -o CSLibReciprocalZoneF7.olean CSLibReciprocalZoneF7.lean
lean -DwarningAsError=true -o CSLibReciprocalFill.olean CSLibReciprocalFill.lean
lean -DwarningAsError=true -o CSLibReciprocalFillF7.olean CSLibReciprocalFillF7.lean
lean -DwarningAsError=true -o CSLibReciprocalBootLoop.olean CSLibReciprocalBootLoop.lean
lean -DwarningAsError=true -o CSLibReciprocalBootLoopF7.olean CSLibReciprocalBootLoopF7.lean
lean -DwarningAsError=true -o CSLibReciprocalAdmission.olean CSLibReciprocalAdmission.lean
lean -DwarningAsError=true -o CSLibReciprocalAdmissionF7.olean CSLibReciprocalAdmissionF7.lean
lean -DwarningAsError=true -o CSLibReciprocalTwoTape.olean CSLibReciprocalTwoTape.lean
lean -DwarningAsError=true -o CSLibReciprocalTwoTapeF7.olean CSLibReciprocalTwoTapeF7.lean
lean -DwarningAsError=true -o CSLibReciprocalBinary.olean CSLibReciprocalBinary.lean
lean -DwarningAsError=true -o CSLibReciprocalBinaryF7.olean CSLibReciprocalBinaryF7.lean
lean -DwarningAsError=true -o CSLibReciprocalRawBoot.olean CSLibReciprocalRawBoot.lean
lean -DwarningAsError=true -o CSLibReciprocalRawBootF7.olean CSLibReciprocalRawBootF7.lean
lean -DwarningAsError=true -o CSLibReciprocalDeblock.olean CSLibReciprocalDeblock.lean
lean -DwarningAsError=true -o CSLibReciprocalCost.olean CSLibReciprocalCost.lean
lean -DwarningAsError=true -o CSLibReciprocalDeblockF7.olean CSLibReciprocalDeblockF7.lean
lean -DwarningAsError=true -o CSLibReciprocalSpread.olean CSLibReciprocalSpread.lean
lean -DwarningAsError=true -o CSLibReciprocalSpreadF7.olean CSLibReciprocalSpreadF7.lean
lean -DwarningAsError=true -o CSLibReciprocalResident.olean CSLibReciprocalResident.lean
lean -DwarningAsError=true -o CSLibReciprocalResidentF7.olean CSLibReciprocalResidentF7.lean
lean -DwarningAsError=true -o CSLibDenseOperandPack.olean CSLibDenseOperandPack.lean
lean -DwarningAsError=true -o CSLibReciprocalSeedDivider.olean CSLibReciprocalSeedDivider.lean
lean -DwarningAsError=true -o CSLibReciprocalSeedTransfer.olean CSLibReciprocalSeedTransfer.lean
lean -DwarningAsError=true -o CSLibDenseMACPrefix.olean CSLibDenseMACPrefix.lean
lean -DwarningAsError=true -o CSLibDenseColdFirstRelay.olean CSLibDenseColdFirstRelay.lean
lean -DwarningAsError=true ScopedAudit.lean
leanchecker CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Correct
leanchecker CSLibReciprocalAdapter
leanchecker CSLibReciprocalAdapterF7
leanchecker CSLibReciprocalDrain
leanchecker CSLibReciprocalDrainF7
leanchecker CSLibReciprocalBoot
leanchecker CSLibReciprocalBootF7
leanchecker CSLibReciprocalZone
leanchecker CSLibReciprocalZoneF7
leanchecker CSLibReciprocalFill
leanchecker CSLibReciprocalFillF7
leanchecker CSLibReciprocalBootLoop
leanchecker CSLibReciprocalBootLoopF7
leanchecker CSLibReciprocalAdmission
leanchecker CSLibReciprocalAdmissionF7
leanchecker CSLibReciprocalTwoTape
leanchecker CSLibReciprocalTwoTapeF7
leanchecker CSLibReciprocalBinary
leanchecker CSLibReciprocalBinaryF7
leanchecker CSLibReciprocalRawBoot
leanchecker CSLibReciprocalRawBootF7
leanchecker CSLibReciprocalDeblock
leanchecker CSLibReciprocalCost
leanchecker CSLibReciprocalDeblockF7
leanchecker CSLibReciprocalSpread
leanchecker CSLibReciprocalSpreadF7
leanchecker CSLibReciprocalResident
leanchecker CSLibReciprocalResidentF7
leanchecker CSLibDenseOperandPack
leanchecker CSLibReciprocalSeedDivider
leanchecker CSLibReciprocalSeedTransfer
leanchecker CSLibDenseMACPrefix
leanchecker CSLibDenseColdFirstRelay
```
