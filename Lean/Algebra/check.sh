#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

pin=$(<lean-toolchain)
expected=${pin##*:v}
actual=$(lake env lean --version)
if [[ "$actual" != "Lean (version $expected,"* ]]; then
  printf 'Expected %s, got %s\n' "$pin" "$actual" >&2
  exit 1
fi

# The field-value link also imports the independent, non-module tape package.
lake build FactorizationAlgebra +FactorizationAlgebra.ReducedAddTapeFieldLink +FactorizationAlgebra.PackedPolynomialCoefficient +FactorizationAlgebra.ConductorFixedScan +FactorizationAlgebra.ForwardPolynomialEncoderLink +FactorizationAlgebra.BinaryCoefficientQuery +FactorizationAlgebra.RawBinaryCoefficientQuery +FactorizationAlgebra.TwoRawCoefficientQueries +FactorizationAlgebra.ConductorWitnessTransfer +FactorizationAlgebra.RestartCoefficientBank +FactorizationAlgebra.ConductorResidueIdeal +FactorizationAlgebra.IteratedCoefficientQueries +FactorizationAlgebra.PackedFieldProduct +FactorizationAlgebra.ConductorPrincipalWords +FactorizationAlgebra.PaidPackedFieldProduct +FactorizationAlgebra.ConductorIdealTrace +FactorizationAlgebra.ConductorIdealPower +FactorizationAlgebra.ConductorEulerTape +FactorizationAlgebra.ConductorReducedForm +FactorizationAlgebra.PaidReciprocalFieldProduct +FactorizationAlgebra.ToomUnsignedProduct +FactorizationAlgebra.MountedToomNormalization +FactorizationAlgebra.ConductorReducedEnum +FactorizationAlgebra.ConductorInitializedEulerTape +FactorizationAlgebra.MountedToomContribution +FactorizationAlgebra.ConductorLiveEulerTape +FactorizationAlgebra.MountedToomReadback +FactorizationAlgebra.ConductorGaussReduce +FactorizationAlgebra.ConductorLiveSplitReply +FactorizationAlgebra.MountedToomOperand +FactorizationAlgebra.ConductorIdealClass +FactorizationAlgebra.ConductorReuseResidue +FactorizationAlgebra.MountedToomLayer +FactorizationAlgebra.ConductorClassEquiv +FactorizationAlgebra.ConductorTrialPrimeReply +FactorizationAlgebra.MountedSchoolbookBase +FactorizationAlgebra.ConductorClassMultiply +FactorizationAlgebra.MountedToomFrameRecycle +FactorizationAlgebra.ConductorReferenceClock +FactorizationAlgebra.MountedToomChildStack +FactorizationAlgebra.ConductorScalarSymbolReply +FactorizationAlgebra.ConductorInputSite +FactorizationAlgebra.MountedToomStackDescent +FactorizationAlgebra.ConductorAlphaProducer +FactorizationAlgebra.MountedToomFullStackCall +FactorizationAlgebra.ConductorQuotientExponentTape +FactorizationAlgebra.ConductorAdmissibleClass +FactorizationAlgebra.ConductorTorsionPackets +FactorizationAlgebra.MountedToomStackLayer +FactorizationAlgebra.ConductorPreparedSymbolClock +FactorizationAlgebra.ConductorTorsionBasis +FactorizationAlgebra.ConductorComputedBetaSymbol +FactorizationAlgebra.MountedToomRawFrame +FactorizationAlgebra.ConductorComputedBetaListSymbol +FactorizationAlgebra.MountedToomNestedLeaf +FactorizationAlgebra.ConductorObservations +FactorizationAlgebra.ConductorRawBetaSymbol +FactorizationAlgebra.ConductorAdaptiveCalibration +FactorizationAlgebra.MountedToomGlobalRoles +FactorizationAlgebra.ConductorUniformSignedIngress +FactorizationAlgebra.ConductorCalibrationDimension +FactorizationAlgebra.MountedToomRoleBase +FactorizationAlgebra.ConductorAffineOffsets +FactorizationAlgebra.ConductorFinalSeparator +FactorizationAlgebra.MountedToomGlobalLayer +FactorizationAlgebra.MountedToomGlobalNonleaf +FactorizationAlgebra.ConductorLocalQuotient +FactorizationAlgebra.ConductorBetaFirst +FactorizationAlgebra.ConductorCompactSupport +FactorizationAlgebra.MountedToomBoundedRecursion +FactorizationAlgebra.MountedToomFlatRecursion +FactorizationAlgebra.CyclotomicReferenceInput +FactorizationAlgebra.ConductorPacketBootstrap +FactorizationAlgebra.MountedToomFlatComplexity +FactorizationAlgebra.ConductorPrimaryFinish +FactorizationAlgebra.MountedToomContinuationBits +FactorizationAlgebra.MountedToomFrameBits
lake build +FactorizationAlgebra.ConductorPrimaryProduct +FactorizationAlgebra.ConductorHilbertMoment +FactorizationAlgebra.ConductorHilbertCaller
# Kernel check of the actual F7 public output, with literal packed records.
lake build +FactorizationAlgebra.PublicFactorOutputCodec
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicFactorOutputCodecKernelFixture.olean PublicFactorOutputCodecKernelFixture.lean
# Kernel check of the actual F7 47-tick raw framer and reference input launch.
lake build +FactorizationAlgebra.PublicFactorInputCodec
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicFactorInputCodecKernelFixture.olean PublicFactorInputCodecKernelFixture.lean
# Kernel check of the actual F7 raw framer and in-place packed range guard.
lake build +FactorizationAlgebra.PublicPackedRangeGate
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicPackedRangeGateKernelFixture.olean PublicPackedRangeGateKernelFixture.lean
# Kernel check of the single charged F7 framer-to-range controller.
lake build +FactorizationAlgebra.PublicFramerRangeHandoff
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicFramerRangeHandoffKernelFixture.olean PublicFramerRangeHandoffKernelFixture.lean
# Kernel check of the actual F7 unary-degree output and preserved inputs.
lake build +FactorizationAlgebra.PublicUnaryDegreeTape
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicUnaryDegreeTapeKernelFixture.olean PublicUnaryDegreeTapeKernelFixture.lean
# Kernel check of the actual F7 zero, constant, linear, and higher dispatch tags.
lake build +FactorizationAlgebra.PublicFirstBranchTape
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicFirstBranchTapeKernelFixture.olean PublicFirstBranchTapeKernelFixture.lean
# Kernel check of the single serialized field-and-coefficient ingress.
lake build +FactorizationAlgebra.PublicSerialIngress
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicSerialIngressKernelFixture.olean PublicSerialIngressKernelFixture.lean
# Kernel check of actual F7/F2 zero/constant output and unopened positive branches.
lake build +FactorizationAlgebra.PublicConstantOutputTape
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicConstantOutputTapeKernelFixture.olean PublicConstantOutputTapeKernelFixture.lean
# Kernel check of F7/F2 monic-linear outputs, nonmonic bypass, and previous modes.
lake build +FactorizationAlgebra.PublicMonicLinearOutputTape
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicMonicLinearOutputTapeKernelFixture.olean PublicMonicLinearOutputTapeKernelFixture.lean
# Kernel check of actual nonmonic power ingress, F7 inversion, F17 borrow and F2 bypass.
lake build +FactorizationAlgebra.PublicNonmonicPowerIngress
lake build +FactorizationAlgebra.PublicHigherNormalizeRows
lake build +FactorizationAlgebra.PublicHigherCutoffDegree
lake build +FactorizationAlgebra.PublicHigherCutoffWidth
lake build +FactorizationAlgebra.PublicHigherCutoffOperands
lake build +FactorizationAlgebra.PublicHigherCutoffProduct
lake build +FactorizationAlgebra.PublicHigherCutoffBase
lake build +FactorizationAlgebra.PublicHigherCutoffSquarePrep
lake build +FactorizationAlgebra.PublicHigherCutoffFourth
lake build +FactorizationAlgebra.PublicHigherCutoffScale
lake build +FactorizationAlgebra.PublicHigherCutoffOrder
lake build +FactorizationAlgebra.PublicHigherCutoffRoute
lake build +FactorizationAlgebra.PublicHigherDerivativeRoute
lake build +FactorizationAlgebra.PublicHigherDerivativeStrideJoin
lake build +FactorizationAlgebra.PublicHigherDerivativeStreamJoin
lake build +FactorizationAlgebra.PublicHigherDerivativeTrimJoin
lake build +FactorizationAlgebra.PublicHigherDerivativeShapeJoin
lake build +FactorizationAlgebra.RetainedGrowthGeometry
lake build +FactorizationAlgebra.RetainedIssuedPowerPreflight
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicHigherDerivativeShapeJoinKernelFixture.olean PublicHigherDerivativeShapeJoinKernelFixture.lean
lake build +FactorizationAlgebra.PublicPowerRawReturn
lake build +FactorizationAlgebra.NumberedOccupiedOverwrite
lake build +FactorizationAlgebra.NumberedPowerReturn
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicNonmonicPowerIngressKernelFixture.olean PublicNonmonicPowerIngressKernelFixture.lean
# Kernel check of physical lower load and same-bank F7 normalization.
lake build +FactorizationAlgebra.PublicNonmonicNormalizedLower
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicNonmonicNormalizedLowerKernelFixture.olean PublicNonmonicNormalizedLowerKernelFixture.lean
# Kernel check of complete raw F7 nonmonic output and preserved old paths.
lake build +FactorizationAlgebra.PublicNonmonicLinearOutput
lake build +FactorizationAlgebra.PublicPowerWrittenResume
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicNonmonicLinearOutputKernelFixture.olean PublicNonmonicLinearOutputKernelFixture.lean
# Kernel check of physical higher-leading capture, the exact F7 source, and the previous low paths.
lake build +FactorizationAlgebra.PublicHigherLeadingCapture
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicHigherLeadingCaptureKernelFixture.olean PublicHigherLeadingCaptureKernelFixture.lean
# Kernel check of same-bank higher leading inverse and preserved F2 paths.
lake build +FactorizationAlgebra.PublicHigherLeadingInverse
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicHigherLeadingInverseKernelFixture.olean PublicHigherLeadingInverseKernelFixture.lean
# Kernel check of the physical stream of all higher normalized rows and exact F7 parser readback.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicHigherNormalizeRowsKernelFixture.olean PublicHigherNormalizeRowsKernelFixture.lean
# Kernel check of the physical derivative-zero guard, both raw F2 branches and literal counter wrap.
lake build +FactorizationAlgebra.PublicHigherDerivativeGuard
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicHigherDerivativeGuardKernelFixture.olean PublicHigherDerivativeGuardKernelFixture.lean
# Kernel check of physical Frobenius stride extraction, exact F2 parser, unopened regular output, and skip/append.
lake build +FactorizationAlgebra.PublicHigherStride
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicHigherStrideKernelFixture.olean PublicHigherStrideKernelFixture.lean
# Kernel check of physical padded derivative output on the regular branch, raw F2/F7 cases, and literal counter wrap.
lake build +FactorizationAlgebra.PublicHigherDerivativeRows
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicHigherDerivativeRowsKernelFixture.olean PublicHigherDerivativeRowsKernelFixture.lean
# Kernel check of physical canonical trimming on the live derivative, exact raw F2/F7 receipts, and literal two-zero suffix.
lake build +FactorizationAlgebra.PublicHigherDerivativeTrim
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicHigherDerivativeTrimKernelFixture.olean PublicHigherDerivativeTrimKernelFixture.lean
# Kernel check of physical fraction-free leading cancellation, exact raw F7 output, and literal modular borrow.
lake build +FactorizationAlgebra.PublicRemainderCancel
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicRemainderCancelKernelFixture.olean PublicRemainderCancelKernelFixture.lean
# Kernel check of physical canonicalization and degree decision on the live cancellation output, with actual F7 zero and continue cases.
lake build +FactorizationAlgebra.PublicRemainderDecision
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicRemainderDecisionKernelFixture.olean PublicRemainderDecisionKernelFixture.lean
# Kernel check of same-bank second fraction-free cancellation on real raw F7 input, copyback, and zero bypass.
lake build +FactorizationAlgebra.PublicRemainderSecond
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicRemainderSecondKernelFixture.olean PublicRemainderSecondKernelFixture.lean
# Kernel check of paid workspace reclaim and unchanged same-bank decision, including actual raw F7 smaller and F2 second-zero.
lake build +FactorizationAlgebra.PublicRemainderSettle
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicRemainderSettleKernelFixture.olean PublicRemainderSettleKernelFixture.lean
# Kernel check of reusable same-bank cancellation and actual raw F2 fourth cancellation after two measured reentries.
lake build +FactorizationAlgebra.PublicRemainderCycle
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicRemainderCycleKernelFixture.olean PublicRemainderCycleKernelFixture.lean
# Kernel check of bounded fixed-divisor pseudo-remainder and actual raw F2 equal-degree continuation followed by fifth zero.
lake build +FactorizationAlgebra.PublicRemainderFinite
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicRemainderFiniteKernelFixture.olean PublicRemainderFiniteKernelFixture.lean
# Kernel check of charged Euclidean role rotation, actual raw F7 resumed cycle and singleton, and F2 zero bypass.
lake build +FactorizationAlgebra.PublicEuclidRotation
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicEuclidRotationKernelFixture.olean PublicEuclidRotationKernelFixture.lean
# Kernel check of the actual Euclidean chain with divisor descent, nonmonic zero terminal and guarded unit terminal.
lake build +FactorizationAlgebra.PublicEuclidChain
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicEuclidChainKernelFixture.olean PublicEuclidChainKernelFixture.lean
# Kernel check of same-bank monic gcd packet emission on the actual Euclidean terminals.
lake build +FactorizationAlgebra.PublicEuclidMonic
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicEuclidMonicKernelFixture.olean PublicEuclidMonicKernelFixture.lean
lake build +FactorizationAlgebra.PublicInitialDerivativeShape
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicInitialDerivativeShapeKernelFixture.olean PublicInitialDerivativeShapeKernelFixture.lean
# Kernel check of actual same-bank monic division, zero remainder, and singleton quotient bypass.
lake build +FactorizationAlgebra.PublicSquarefreeDivision
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicSquarefreeDivisionKernelFixture.olean PublicSquarefreeDivisionKernelFixture.lean
# Kernel check of the first physical quotient-row write and exact rejoin to the original subtraction.
lake build +FactorizationAlgebra.PublicQuotientFirst
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicQuotientFirstKernelFixture.olean PublicQuotientFirstKernelFixture.lean
# Kernel check of two real quotient writes on one resident lane, skipped shifts, and zero cleanup.
lake build +FactorizationAlgebra.PublicQuotientResident
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicQuotientResidentKernelFixture.olean PublicQuotientResidentKernelFixture.lean
# Kernel check of canonical same-lane quotient emission, exact gap quotient, and singleton alias.
lake build +FactorizationAlgebra.PublicQuotientTerminal
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicQuotientTerminalKernelFixture.olean PublicQuotientTerminalKernelFixture.lean
# Kernel check of reusable actual quotient reentry and the genuine canonical three-cut raw result.
lake build +FactorizationAlgebra.PublicQuotientLoop
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicQuotientLoopKernelFixture.olean PublicQuotientLoopKernelFixture.lean
# Kernel check of the authored CR split and original cleanup with resident quotient unchanged before the write.
lake build +FactorizationAlgebra.PublicRecordedCut
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicRecordedCutKernelFixture.olean PublicRecordedCutKernelFixture.lean
# Kernel check of exact finite resident quotient completion from the unchanged charged cancellation clock.
lake build +FactorizationAlgebra.PublicQuotientComplete
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicQuotientCompleteKernelFixture.olean PublicQuotientCompleteKernelFixture.lean
# Kernel check of actual fresh Euclid return, first paid leading-one quotient and same-bank continuation.
lake build +FactorizationAlgebra.PublicQuotientFresh
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicQuotientFreshKernelFixture.olean PublicQuotientFreshKernelFixture.lean
# Kernel check of raw normalized derivative, actual Euclidean admission, nonunit stop and canonical quotient.
lake build +FactorizationAlgebra.PublicQuotientRaw
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicQuotientRawKernelFixture.olean PublicQuotientRawKernelFixture.lean
# Actual raw initializer lanes and their semantic squarefree inner handoff.
lake build +FactorizationAlgebra.PublicQuotientInner
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicQuotientInnerKernelFixture.olean PublicQuotientInnerKernelFixture.lean
# Compute the actual first squarefree gcd on preserved mounted inputs.
lake build +FactorizationAlgebra.PublicSquarefreeGcd
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicSquarefreeGcdKernelFixture.olean PublicSquarefreeGcdKernelFixture.lean
# Run both actual first squarefree quotients on the same returned mounted gcd.
lake build +FactorizationAlgebra.PublicSquarefreeFirstQuotients
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicSquarefreeFirstQuotientsIngressFixture.olean PublicSquarefreeFirstQuotientsIngressFixture.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicSquarefreeFirstQuotientsKernelFixture.olean PublicSquarefreeFirstQuotientsKernelFixture.lean
# Frame the actual tag-one block and leave the same next squarefree layer at tag two.
lake build +FactorizationAlgebra.PublicSquarefreeLayerFrame
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicSquarefreeLayerFrameKernelFixture.olean PublicSquarefreeLayerFrameKernelFixture.lean
# Continue from the actual same-bank tag-two frame with exact recorded division.
lake build +FactorizationAlgebra.PublicSquarefreeLayerTwo
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicSquarefreeLayerTwoKernelFixture.olean PublicSquarefreeLayerTwoKernelFixture.lean
# Append the actual second tag using the same serialized output and shared block writer.
lake build +FactorizationAlgebra.PublicSquarefreeLayerTwoWire
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicSquarefreeLayerTwoWireKernelFixture.olean PublicSquarefreeLayerTwoWireKernelFixture.lean
# Actual same-lane first filtration on the admitted exact-divisor case.
lake build +FactorizationAlgebra.PublicSquarefreeFirst
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicSquarefreeFirstKernelFixture.olean PublicSquarefreeFirstKernelFixture.lean
# Actual squarefree split-lane tags and the next canonical unit.
lake build +FactorizationAlgebra.PublicSquarefreeDisposition
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicSquarefreeDispositionKernelFixture.olean PublicSquarefreeDispositionKernelFixture.lean
# Physically serialize actual squarefree blocks with the public factor codec.
lake build +FactorizationAlgebra.PublicSquarefreeBlockCodec
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicSquarefreeBlockCodecKernelFixture.olean PublicSquarefreeBlockCodecKernelFixture.lean
# Kernel check of clean first-smaller/zero recovery, a physical unit alias, and unchanged failure tags.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicQuotientFirstBypassKernelFixture.olean PublicQuotientFirstBypassKernelFixture.lean
# Kernel check of true late unit and the original normalized input alias with a never-opened quotient lane.
lake build +FactorizationAlgebra.PublicQuotientUnit
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicQuotientUnitKernelFixture.olean PublicQuotientUnitKernelFixture.lean
lake env lean -t0 -DwarningAsError=true HermitePreparedSmoke.lean
lake env lean -t0 -DwarningAsError=true FirstMarkNormColumnsSmoke.lean
lake env lean -t0 -DwarningAsError=true FirstMarkInfinitySmoke.lean
lake env lean -t0 -DwarningAsError=true FirstMarkN4Smoke.lean
lake env lean -t0 -DwarningAsError=true FirstMarkSourceSmoke.lean
lake env lean -t0 -DwarningAsError=true FirstMarkRootedN4Smoke.lean
lake env lean -t0 -DwarningAsError=true FirstMarkInterleaveSmoke.lean
lake env lean -t0 -DwarningAsError=true FirstMarkPositiveF7Smoke.lean
lake env lean -t0 -DwarningAsError=true FirstMarkPostNormSmoke.lean
lake build +FactorizationAlgebra.RetainedNextNormTargetFixture
# Actual F7 prior-round return and exact next-target identities (no next solve).
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedNextNormTargetFixture.lean
lake build +FactorizationAlgebra.RetainedNativeListedS2F7
# Kernel checks on the actual one-level retained selection and original-order F7 valuation bucket.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedNativeListedS2F7.lean
lake build +FactorizationAlgebra.RetainedQuotientS2F7
# Kernel checks on the actual one-level S2 caller with no supplied mark enumeration.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedQuotientS2F7.lean
lake build +FactorizationAlgebra.RetainedQuotientNativeF7
# Kernel checks on the root-free original-chart native reader and actual retained handoff.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedQuotientNativeF7.lean
lake build +FactorizationAlgebra.RetainedMarkedPivotFixture +FactorizationAlgebra.RetainedPostFirstReceivedFixture
# Kernel equalities for the reached mixed pivot and selected-column cyclic readback.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedMarkedPivotFixture.lean
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedPostFirstReceivedFixture.lean
lake build +FactorizationAlgebra.RetainedMarkedNativeTowerF5 +FactorizationAlgebra.RetainedMarkedNativeTowerF7
# Kernel checks: actual native mixed-pivot stop and genuine F7 first-lift boundary.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedMarkedNativeTowerF5.lean
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedMarkedNativeTowerF7.lean
# Compare true natural widths before pooling and label both original root classes.
lake build +FactorizationAlgebra.RetainedMarkedWidthGate
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/FactorizationAlgebra/RetainedMarkedWidthGateF5.olean FactorizationAlgebra/RetainedMarkedWidthGateF5.lean
# Assemble exact shared finite and normalized leading entries only after the uniform width reply.
lake build +FactorizationAlgebra.RetainedMarkedOuterFrame
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/FactorizationAlgebra/RetainedMarkedOuterFrameF5.olean FactorizationAlgebra/RetainedMarkedOuterFrameF5.lean
# Dispatch the true width split or the literal shared frame into the existing marked solver.
lake build +FactorizationAlgebra.RetainedMarkedWidthDispatch
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/FactorizationAlgebra/RetainedMarkedWidthDispatchF7.olean FactorizationAlgebra/RetainedMarkedWidthDispatchF7.lean
lake build +FactorizationAlgebra.RetainedIssuedMergeIdealF7
# Strict kernel replay of the actual merge with nonconstant determinant (no executable matrix claim).
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedIssuedMergeIdealF7.lean
lake build +FactorizationAlgebra.RetainedIssuedOuterF7
# Kernel-replay the actual terminal and descending merges and their original finite packets.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedIssuedOuterF7.lean
lake build +FactorizationAlgebra.RetainedIssuedOuterS2F7
# Kernel-replay the factor-free last search on the actual two issued F7 levels.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedIssuedOuterS2F7.lean
lake build +FactorizationAlgebra.RetainedIssuedOuterNativeF7
# Kernel-replay native reading on the selected packet from the actual two issued F7 levels.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedIssuedOuterNativeF7.lean
# Kernel-replay both literal strips and the original-chart early labels on a supplied F7 packet.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedEarlyDenominatorF7.olean RetainedEarlyDenominatorF7.lean
# Kernel-replay the actually selected F7 index 1 and native handoff, without prescribing its final tag.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedIssuedEarlyDenominatorF7.olean RetainedIssuedEarlyDenominatorF7.lean
# Kernel-replay a supplied larger F7 chart: the original split passes and a padding-only split fails.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedPaddedMaskRestrictionF7.olean RetainedPaddedMaskRestrictionF7.lean
# Replay the actual F11 tournament cell, its varying reduction, and the proper child projection.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedVaryingCellF11.olean RetainedVaryingCellF11.lean
# Replay the actual F11 binary-digit weighted traces and acquired varying cell.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedAcquiredNeighborsF11.olean RetainedAcquiredNeighborsF11.lean
# Replay the actual F43 regular tournament and guarded Newton cubic fibres.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonNeighborsF43.olean RetainedNewtonNeighborsF43.lean
# Kernel-replay parent divisibility and the original edge guard on the same acquired F43 cell.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonCellProjectionF43.olean RetainedNewtonCellProjectionF43.lean
# Kernel-replay the F43 closure counts and the mixed mask on the same acquired cell.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonCellCountF43.olean RetainedNewtonCellCountF43.lean
# Kernel-replay the F43 singleton test, uniform linear child, and exact original-mask projection.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonCellSingletonF43.olean RetainedNewtonCellSingletonF43.lean
# Kernel-replay the F43 degree-two complement child, rejected singleton request, and relative projection.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonCellUniformF43.olean RetainedNewtonCellUniformF43.lean
# Kernel-replay the F23 nonuniform masked count and first native split at level zero.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonCellNativeCountF23.olean RetainedNewtonCellNativeCountF23.lean
# Kernel-replay native F23, relative F43, and unchanged F7 outcomes of the same binary product pass.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonCellBinaryPassFixtures.olean RetainedNewtonCellBinaryPassFixtures.lean
# Kernel-replay all bounded DD-transpose levels: complete F43 partition and first F23 native hit.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonCellAllLevelsFixtures.olean RetainedNewtonCellAllLevelsFixtures.lean
# Kernel-replay genuine F43 live-atom insertion, historical labels, and exact pending tasks without executing them.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonCellHistoryF43.olean RetainedNewtonCellHistoryF43.lean
# Kernel-replay genuine F43 queued product and transpose evaluations and invalid-label rejection.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonHistoryEvalF43.olean RetainedNewtonHistoryEvalF43.lean
# Kernel-replay exact no-change on all three F43 live atoms for the actual historical product task.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonHistoryAtomF43.olean RetainedNewtonHistoryAtomF43.lean
# Kernel-replay exact F43 queue head consumption and the untouched next product task.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonHistoryStepF43.olean RetainedNewtonHistoryStepF43.lean
# Kernel-replay exact F43 converse-atom commit and preservation of the live queue head.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonHistoryCommitF43.olean RetainedNewtonHistoryCommitF43.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonHistoryRunF43.olean RetainedNewtonHistoryRunF43.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonHistoryBudgetF43.olean RetainedNewtonHistoryBudgetF43.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonHistoryStabilityF43.olean RetainedNewtonHistoryStabilityF43.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonHistoryRowBudgetF43.olean RetainedNewtonHistoryRowBudgetF43.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedNewtonHistorySpanF43.olean RetainedNewtonHistorySpanF43.lean
lake build +FactorizationAlgebra.RetainedTaggedNativeFixture
# Kernel-replay the genuine reached F5 early tag and F7 regular input boundary.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedTaggedNativeFixture.lean
lake build +FactorizationAlgebra.RetainedDenseBranchSourceF7
# Kernel-replay the F7 source root from the first norm table: regular read and actual pole rejection.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseBranchSourceF7.lean
lake build +FactorizationAlgebra.RetainedDenseBranchCRTF7
# Kernel-replay the F7 CRT row across all original marks and the pole guard.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseBranchCRTF7.lean
lake build +FactorizationAlgebra.RetainedDenseBranchFractionsF7
# Kernel-replay preparation of the real first F7 reduced columns and the same N4 unit.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseBranchFractionsF7.lean
lake build +FactorizationAlgebra.RetainedDenseNormLeadingF7
# Kernel-replay both dense F7 norm frames and the actual per-sheet height guard.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseNormLeadingF7.lean
lake build +FactorizationAlgebra.RetainedDenseNormWidthF7
# Kernel-replay all nine widths from the issued F7 reduced basis and the same N4 unit.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseNormWidthF7.lean
lake build +FactorizationAlgebra.RetainedFirstRoundedRowsF7
# Kernel-replay the actual first F7 unit's orbit ideal congruences and common modulus.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstRoundedRowsF7.lean
lake build +FactorizationAlgebra.RetainedFirstRoundedKernelF7
# Kernel-replay checked elimination and span for the actual first-issued F7 unit.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstRoundedKernelF7.lean
lake build +FactorizationAlgebra.RetainedFirstRoundedColengthF7
# Kernel-replay the actual first-issued F7 unit's returned pivot count as colength.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstRoundedColengthF7.lean
lake build +FactorizationAlgebra.RetainedWeightedAffineColengthF7
# Replay the weighted affine degree on the same issued F7 pivot count.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedWeightedAffineColengthF7.lean
lake build +FactorizationAlgebra.RetainedFirstRoundedPivotProductF7
# Kernel-replay the actual first-issued F7 unit's rounded divisor and true marked ideal product.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstRoundedPivotProductF7.lean
lake build +FactorizationAlgebra.RetainedFirstRoundedShiftedBasisF7
# Kernel-replay shifted reduction of the actual first-issued F7 rounded product columns.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstRoundedShiftedBasisF7.lean
# Streaming polynomial-reference pivot bank; F7 products are actual dense affine packets.
lake build +FactorizationAlgebra.RetainedStreamingPivotBank
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedStreamingPivotBank.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedStreamingPivotBankF7.olean RetainedStreamingPivotBankF7.lean
# Dense same-bank step and exact F7 cancellation replay (the fixture meta-imports ZMod interpreter IR).
lake build +Mathlib.Algebra.Field.ZMod +FactorizationAlgebra.RetainedDensePivotCancel
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDensePivotCancel.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedDensePivotCancelF7.olean RetainedDensePivotCancelF7.lean
# Full same-bank F7 execution after the cancellation fixture and its ZMod interpreter IR.
lake build +FactorizationAlgebra.RetainedDensePivotRun
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDensePivotRun.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedDensePivotRunF7.olean RetainedDensePivotRunF7.lean
# The unchanged terminal F7 bank is an ordered basis of the issued second effective ideal.
lake build +FactorizationAlgebra.RetainedDensePivotIdeal +FactorizationAlgebra.RetainedComplementaryPrefixIdeal
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDensePivotIdeal.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedDensePivotIdealF7.olean RetainedDensePivotIdealF7.lean
# The unchanged J2 bank feeds the literal next orbit stage; retained F7 root fixture IR is required.
lake build +FactorizationAlgebra.RetainedDenseOrbitStage
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseOrbitStage.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedDenseOrbitStageF7.olean RetainedDenseOrbitStageF7.lean
# Fixed-seed dense orbit prefix, with actual F7 J1/J2/J3 execution and prior fixture IR.
lake build +FactorizationAlgebra.RetainedDenseOrbitPrefix
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseOrbitPrefix.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedDenseOrbitPrefixF7.olean RetainedDenseOrbitPrefixF7.lean
# On-demand orbit cursor; the prior prefix fixture and phase IR are required for exact F7 replay.
lake build +FactorizationAlgebra.RetainedDenseOrbitCursor
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseOrbitCursor.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedDenseOrbitCursorF7.olean RetainedDenseOrbitCursorF7.lean
# One-slot bank updates with exact cursor replay and earlier F7 fixture IR.
lake build +FactorizationAlgebra.RetainedDenseOrbitSlot
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseOrbitSlot.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedDenseOrbitSlotF7.olean RetainedDenseOrbitSlotF7.lean
# Complementary prefix packets: the exact F7 fixture uses the preceding slot and phase IR.
lake build +FactorizationAlgebra.RetainedDenseComplementaryPacket
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseComplementaryPacket.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedDenseComplementaryPacketF7.olean RetainedDenseComplementaryPacketF7.lean
# Single-pass complementary grade capture, with exact comparison of all original F7 Hasse slots.
lake build +FactorizationAlgebra.RetainedDenseGradeStream
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseGradeStream.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedDenseGradeStreamF7.olean RetainedDenseGradeStreamF7.lean
# Literal reduced seed bank and computed same-issued F7 final-grade infinity widths.
lake build +FactorizationAlgebra.RetainedDenseReducedSeed
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseReducedSeed.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedDenseReducedSeedF7.olean RetainedDenseReducedSeedF7.lean
# Positive successors and the separately reduced seed, with all original-mark and Laurent slots.
lake build +FactorizationAlgebra.RetainedDenseReducedGrades
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseReducedGrades.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedDenseReducedGradesF7.olean RetainedDenseReducedGradesF7.lean
# Actual second finite N4 frame: kernel CRT proof and bounded nonmonic admission probe.
lake build +FactorizationAlgebra.RetainedDenseReducedN4Frame
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseReducedN4Frame.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedDenseReducedN4FrameF7.olean RetainedDenseReducedN4FrameF7.lean
lake build +FactorizationAlgebra.RetainedQuotientBranchResidues
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedQuotientBranchResidues.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedQuotientBranchResiduesF7.olean RetainedQuotientBranchResiduesF7.lean
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstPairJets.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedFirstPairJetsF7.olean RetainedFirstPairJetsF7.lean
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstNativePhase.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedFirstNativePhaseF5.olean RetainedFirstNativePhaseF5.lean
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstPairAssembly.lean
lake build +FactorizationAlgebra.RetainedFirstGradeZero
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedFirstPairAssemblyF5.olean RetainedFirstPairAssemblyF5.lean
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstPairLeading.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedFirstPairLeadingF5.olean RetainedFirstPairLeadingF5.lean
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstPairReceive.lean
lake build +FactorizationAlgebra.RetainedFirstCertifiedReceive
lake build +FactorizationAlgebra.RetainedOrbitScalarTransport
lake build +FactorizationAlgebra.RetainedOrbitCancelTransport
lake build +FactorizationAlgebra.RetainedOrbitPrefixTransport
lake build +FactorizationAlgebra.RetainedGrowthRootAdmission
lake build +FactorizationAlgebra.RetainedOrderOneResidue
lake build +FactorizationAlgebra.RetainedMarkedSeedMembership
lake build +FactorizationAlgebra.RetainedAllSheetLeading
lake build +FactorizationAlgebra.RetainedReachedAllSheetLeading
lake build +FactorizationAlgebra.RetainedCertifiedPairWindowAllSheet
lake build +FactorizationAlgebra.RetainedSharedFiniteRead
lake build +FactorizationAlgebra.RetainedSharedLeadingDen
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedFirstPairReceiveF5.olean RetainedFirstPairReceiveF5.lean
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedPrimaryPairWindow.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedPrimaryPairWindowF5.olean RetainedPrimaryPairWindowF5.lean
lake build +FactorizationAlgebra.RetainedQuotientBranchFrame
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedQuotientBranchFrame.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedQuotientBranchFrameF7.olean RetainedQuotientBranchFrameF7.lean
# Actual normalized second N4 frame: kernel solve/receiver and bounded F7 gauge probe.
lake build +FactorizationAlgebra.RetainedDenseReducedN4Leading
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseReducedN4Leading.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedDenseReducedN4LeadingF7.olean RetainedDenseReducedN4LeadingF7.lean
lake build +FactorizationAlgebra.RetainedQuotientObservedLeading
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedQuotientObservedLeading.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedQuotientObservedLeadingF7.olean RetainedQuotientObservedLeadingF7.lean
lake build +FactorizationAlgebra.RetainedQuotientReachedReceive
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedQuotientReachedReceive.lean
# Actual same-selected N4 wrap fraction and next-ideal test, checked on F7 in the kernel.
lake build +FactorizationAlgebra.RetainedDenseN4Refresh
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedDenseN4Refresh.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedDenseN4RefreshF7.olean RetainedDenseN4RefreshF7.lean
lake build +FactorizationAlgebra.RetainedFirstRoundedDualWidthF7
# Kernel-replay the actual first-issued F7 rounded basis and its b=1 dual widths.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstRoundedDualWidthF7.lean
lake build +FactorizationAlgebra.RetainedCubicOrbitGcdF7
# Kernel-replay the actual first-issued F7 rounded cubic 27-product row-zero gcd.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedCubicOrbitGcdF7.lean
# Kernel check of monic readback from all original row-zero coordinates.
lake build +FactorizationAlgebra.RetainedPrincipalRowZeroGcd
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/RetainedPrincipalRowZeroGcdF7.olean RetainedPrincipalRowZeroGcdF7.lean
lake build +FactorizationAlgebra.RetainedFirstRoundedCubicGradeTwoF7
# Kernel-replay the same first-issued F7 cubic grade-two finite and leading packet.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstRoundedCubicGradeTwoF7.lean
lake build +FactorizationAlgebra.RetainedFirstRoundedCubicGeometryF7
# Kernel-replay all nine genuine cubic columns, widths and leading values on the same first-issued F7 unit.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstRoundedCubicGeometryF7.lean
lake build +FactorizationAlgebra.RetainedCubicHasseTargetF7
# Kernel-replay the quotient-free cubic Hasse target on the same first-issued F7 unit.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedCubicHasseTargetF7.lean
lake build +FactorizationAlgebra.RetainedCubicBranchTemplateF7
# Kernel-replay all guarded root-free branch template slots on the same first-issued F7 unit.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedCubicBranchTemplateF7.lean
lake build +FactorizationAlgebra.RetainedFirstRoundedCubicCRTF7
# Kernel-replay the conditional CRT on the same first-issued F7 unit plus independent scalar admission controls.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstRoundedCubicCRTF7.lean
lake build +FactorizationAlgebra.RetainedFirstAlternateF7Leading
# Separate first F7 root port [1,6,1]: checked affine cutoff and leading boundary on its own bounded return.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstAlternateF7Leading.lean
lake build +FactorizationAlgebra.RetainedFirstAlternateF7Target
# Same alternate F7 return: exact global vector and unit, rounded divisor, and normalized Hasse target.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstAlternateF7VectorWrap.lean
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstAlternateF7Target.lean
lake build +FactorizationAlgebra.RetainedFirstAlternateF7SecondN4
# Actual second alternate F7 norm via one admitted original-chart matrix and one selected vector.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstAlternateF7SecondN4.lean
lake build +FactorizationAlgebra.RetainedCubicGradeTwoDenseF7
# Direct dense grade-two bank, same issued and selected F7 trace, and fold/guard control.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedCubicGradeTwoDenseF7.lean
lake build +FactorizationAlgebra.RetainedComplementaryPrefixF7
# All finite grades on the actual alternate F7 divisor; preserve the issued grade-two basis.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedComplementaryPrefixF7.lean
lake build +FactorizationAlgebra.RetainedUniformOrbitPrincipalF7
# Actual F7 orbit column readback and separate positive-mark geometric control.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedUniformOrbitPrincipalF7.lean
lake build +FactorizationAlgebra.RetainedComplementaryReducedWidthF7 +FactorizationAlgebra.RetainedComplementaryLaurentF11
# Same-issued F7 grade-two widths and independent q=5 Laurent phase control.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedComplementaryReducedWidthF7.lean
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedComplementaryLaurentF11.lean
lake build +FactorizationAlgebra.RetainedSignedOuterIdealF7
# Same-issued F7 signed-outer canonical denominator and corrected ideal.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedSignedOuterIdealF7.lean
lake build +FactorizationAlgebra.RetainedSignedOuterDenseMergeF7
# Same-issued F7 dense division on 27 cached products, plus a perturbed remainder control.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedSignedOuterDenseMergeF7.lean
lake build +FactorizationAlgebra.RetainedSignedOuterRowZeroF7
# Original F7 double marked divisor: full-orbit NS differs from the pre-orbit row-zero gcd.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedSignedOuterRowZeroF7.lean
lake build +FactorizationAlgebra.RetainedSignedOuterSeed
# The retained earlier root-name orbit fixture is already mounted; the S-seed smoke uses its exact rows.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/FactorizationAlgebra/RetainedSignedOuterSeedF7.olean FactorizationAlgebra/RetainedSignedOuterSeedF7.lean
lake build +FactorizationAlgebra.RetainedSignedOuterCursor
# Actual S seed through on-demand prefinal prefix and final row-zero read; doubled marked F7 emits X².
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/FactorizationAlgebra/RetainedSignedOuterCursorF7.olean FactorizationAlgebra/RetainedSignedOuterCursorF7.lean
lake build +FactorizationAlgebra.RetainedSignedOuterDenominatorCursor
# Read cached original I orbit NI and divide by the issued S word; retain exact earlier F7 imports.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/FactorizationAlgebra/RetainedSignedOuterDenominatorCursorF7.olean FactorizationAlgebra/RetainedSignedOuterDenominatorCursorF7.lean
lake build +FactorizationAlgebra.RetainedSignedOuterReducedMerge
# Actual reduced JT return divided by issued NS; the marked F7 control distinguishes the wrong d.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/FactorizationAlgebra/RetainedSignedOuterReducedMergeF7.olean FactorizationAlgebra/RetainedSignedOuterReducedMergeF7.lean
lake build +FactorizationAlgebra.RetainedSignedOuterHermite
# Feed the actual returned reduced finite rows and issued denominator to the unchanged reference solve.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/FactorizationAlgebra/RetainedSignedOuterHermiteF7.olean FactorizationAlgebra/RetainedSignedOuterHermiteF7.lean
lake build +FactorizationAlgebra.RetainedSignedOuterPivotBox
# Read the exact reference width from the already returned pivot diagonal; retain the same solver.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/FactorizationAlgebra/RetainedSignedOuterPivotBoxF7.olean FactorizationAlgebra/RetainedSignedOuterPivotBoxF7.lean
lake build +FactorizationAlgebra.RetainedSignedOuterInfinityMerge
# Use actual named-sheet differences for the same selected Hermite solver, retaining the issued finite input.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/FactorizationAlgebra/RetainedSignedOuterInfinityMergeF7.olean FactorizationAlgebra/RetainedSignedOuterInfinityMergeF7.lean
lake build +FactorizationAlgebra.RetainedSignedOuterDenseHermite
# Run the unchanged finite Hermite selector directly on the received dense quotient and named sheets.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/FactorizationAlgebra/RetainedSignedOuterDenseHermiteF7.olean FactorizationAlgebra/RetainedSignedOuterDenseHermiteF7.lean
lake build +FactorizationAlgebra.RetainedSignedOuterDenseNumerator
# Emit the common numerator from the same selected vector and retain the issued denominator.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/FactorizationAlgebra/RetainedSignedOuterDenseNumeratorF7.olean FactorizationAlgebra/RetainedSignedOuterDenseNumeratorF7.lean
lake build +FactorizationAlgebra.RetainedSignedOuterReturnIdeal
# Authenticate the cleared return ideal using the already issued orbit cache and numerator.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/FactorizationAlgebra/RetainedSignedOuterReturnIdealF7.olean FactorizationAlgebra/RetainedSignedOuterReturnIdealF7.lean
lake build +FactorizationAlgebra.MountedToomFlatCutoffBits
lake env lean -t0 -DwarningAsError=true MountedToomFlatCutoffBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRawLeftBits
lake env lean -t0 -DwarningAsError=true MountedToomFlatRawLeftBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRawTailBits
lake env lean -t0 -DwarningAsError=true MountedToomFlatRawTailBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRawFanBits
lake env lean -t0 -DwarningAsError=true MountedToomFlatRawFanBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatFanIngressBits
# Preserve the strict kernel fixture module for its axiom report in Audit.lean.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatFanIngressBitsSmoke.olean MountedToomFlatFanIngressBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatOperandIngressBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatOperandIngressBitsSmoke.olean MountedToomFlatOperandIngressBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatOperandSignedBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatOperandSignedBitsSmoke.olean MountedToomFlatOperandSignedBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatFirstLimbBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatFirstLimbBitsSmoke.olean MountedToomFlatFirstLimbBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatNextLimbBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatNextLimbBitsSmoke.olean MountedToomFlatNextLimbBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatLaterSignedBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatLaterSignedBitsSmoke.olean MountedToomFlatLaterSignedBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatNextLeftLimbBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatNextLeftLimbBitsSmoke.olean MountedToomFlatNextLeftLimbBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatLeftExitBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatLeftExitBitsSmoke.olean MountedToomFlatLeftExitBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRightFirstBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatRightFirstBitsSmoke.olean MountedToomFlatRightFirstBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRightSecondBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatRightSecondBitsSmoke.olean MountedToomFlatRightSecondBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatNextRightLimbBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatNextRightLimbBitsSmoke.olean MountedToomFlatNextRightLimbBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatFirstChildBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatFirstChildBitsSmoke.olean MountedToomFlatFirstChildBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatLastRightChildBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatLastRightChildBitsSmoke.olean MountedToomFlatLastRightChildBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatOperandLoopBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatOperandLoopBitsSmoke.olean MountedToomFlatOperandLoopBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatNodeChildBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatNodeChildBitsSmoke.olean MountedToomFlatNodeChildBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatNestedNodeBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatNestedNodeBitsSmoke.olean MountedToomFlatNestedNodeBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatNestedResumeBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatNestedResumeBitsSmoke.olean MountedToomFlatNestedResumeBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatNestedFinishBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatNestedFinishBitsSmoke.olean MountedToomFlatNestedFinishBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatNestedSiblingBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatNestedSiblingBitsSmoke.olean MountedToomFlatNestedSiblingBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatBasePrefixCharge
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatBasePrefixChargeSmoke.olean MountedToomFlatBasePrefixChargeSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatChildPrepBits
lake build +FactorizationAlgebra.MountedToomFlatChildLeftBits
lake build +FactorizationAlgebra.MountedToomFlatChildRightBits
lake build +FactorizationAlgebra.MountedToomFlatNestedBaseBits
lake build +FactorizationAlgebra.MountedToomFlatBaseSeedBits
lake build +FactorizationAlgebra.MountedToomFlatBaseFirstRowBits
lake build +FactorizationAlgebra.MountedToomFlatBaseDelayBits
lake build +FactorizationAlgebra.MountedToomFlatBaseZeroRowsBits
lake build +FactorizationAlgebra.MountedToomFlatBaseCopyBits
lake build +FactorizationAlgebra.MountedSchoolbookBase +FactorizationAlgebra.MountedToomFlatBaseWipeBits
lake build +FactorizationAlgebra.MountedToomFlatBasePopBits
lake build +FactorizationAlgebra.MountedToomFlatScheduledChildBits
lake build +FactorizationAlgebra.MountedToomFlatScheduledBaseBits
lake build +FactorizationAlgebra.MountedToomFlatInterpolationEntryBits
lake build +FactorizationAlgebra.MountedToomFlatInterpolationSweepBits
lake build +FactorizationAlgebra.MountedToomFlatDividerAdmissionBits
lake build +FactorizationAlgebra.MountedToomNormalizeBits +FactorizationAlgebra.MountedToomFlatDividerFinishBits
lake build +FactorizationAlgebra.MountedToomFlatNonleafReclaimBits
lake build +FactorizationAlgebra.MountedToomFlatNonleafPopBits
lake build +FactorizationAlgebra.MountedToomFlatReadbackReturnBits
lake build +FactorizationAlgebra.MountedToomFlatActiveNonleafPopBits
lake build +FactorizationAlgebra.MountedToomFlatNonleafSuccessorBits
lake build +FactorizationAlgebra.MountedToomFlatNonleafGrandchildrenBits
lake build +FactorizationAlgebra.MountedToomFlatNonleafPrefixReturnBits
lake build +FactorizationAlgebra.MountedToomFlatNonleafSibling18Bits
lake build +FactorizationAlgebra.MountedToomFlatRootWidth19Bits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatRootWidth19BitsSmoke.olean MountedToomFlatRootWidth19BitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRootRadixBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatRootRadixBitsSmoke.olean MountedToomFlatRootRadixBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRootDecodeBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatRootDecodeBitsSmoke.olean MountedToomFlatRootDecodeBitsSmoke.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatChildPrepBitsSmoke.olean MountedToomFlatChildPrepBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatBaseMixedBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatBaseMixedBitsSmoke.olean MountedToomFlatBaseMixedBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatBaseSixBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatBaseSixBitsSmoke.olean MountedToomFlatBaseSixBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRootReciprocalBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatRootReciprocalBitsSmoke.olean MountedToomFlatRootReciprocalBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRootQuotientBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatRootQuotientBitsSmoke.olean MountedToomFlatRootQuotientBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRootTrialBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatRootTrialBitsSmoke.olean MountedToomFlatRootTrialBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRootCorrectionBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatRootCorrectionBitsSmoke.olean MountedToomFlatRootCorrectionBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRootFinishBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatRootFinishBitsSmoke.olean MountedToomFlatRootFinishBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRootResidentRadix
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatRootResidentRadixSmoke.olean MountedToomFlatRootResidentRadixSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRootResidentLoop
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatRootResidentLoopSmoke.olean MountedToomFlatRootResidentLoopSmoke.lean
lake build +FactorizationAlgebra.ReciprocalBatchSlots
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ReciprocalBatchSlotsSmoke.olean ReciprocalBatchSlotsSmoke.lean
lake build +FactorizationAlgebra.MountedReciprocalBatchHighSlot
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedReciprocalBatchHighSlotSmoke.olean MountedReciprocalBatchHighSlotSmoke.lean
lake build +FactorizationAlgebra.MountedReciprocalBatchHighPass
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedReciprocalBatchHighPassSmoke.olean MountedReciprocalBatchHighPassSmoke.lean
lake build +FactorizationAlgebra.MountedReciprocalBatchTrial
lake build +FactorizationAlgebra.MountedReciprocalBatchToomTrial
lake build +FactorizationAlgebra.MountedToomFixedSchedule
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedReciprocalBatchTrialSmoke.olean MountedReciprocalBatchTrialSmoke.lean
lake build +FactorizationAlgebra.MountedReciprocalBatchCorrection
lake build +FactorizationAlgebra.MountedReciprocalBatchCorrectionLoop
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedReciprocalBatchCorrectionSmoke.olean MountedReciprocalBatchCorrectionSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatBaseSixPopBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatBaseSixPopBitsSmoke.olean MountedToomFlatBaseSixPopBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRoutedChildBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatRoutedChildBitsSmoke.olean MountedToomFlatRoutedChildBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatRoutedBaseReturnBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatRoutedBaseReturnBitsSmoke.olean MountedToomFlatRoutedBaseReturnBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatBasePrefixBits
lake build +FactorizationAlgebra.MountedToomFlatBaseReadbackBits
lake build +FactorizationAlgebra.MountedToomFlatSignedSweepBits
lake build +FactorizationAlgebra.MountedToomFlatFullReadbackBits
lake build +FactorizationAlgebra.MountedToomFlatNormalizeBits
lake build +FactorizationAlgebra.MountedToomFlatActiveReclaimBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatBasePrefixBitsSmoke.olean MountedToomFlatBasePrefixBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatResumeDispatchBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatResumeDispatchBitsSmoke.olean MountedToomFlatResumeDispatchBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatResumePorts
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatResumePortsSmoke.olean MountedToomFlatResumePortsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatPortShallowPrefix
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatPortShallowPrefixSmoke.olean MountedToomFlatPortShallowPrefixSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatPortRootReturn
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatPortRootReturnSmoke.olean MountedToomFlatPortRootReturnSmoke.lean
lake build +FactorizationAlgebra.MountedToomAmbientRootEntry
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomAmbientRootEntrySmoke.olean MountedToomAmbientRootEntrySmoke.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatActiveNonleafPopBitsSmoke.olean MountedToomFlatActiveNonleafPopBitsSmoke.lean
lake build +FactorizationAlgebra.MountedToomFlatMixedParentReturnBits
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/MountedToomFlatMixedParentReturnBitsSmoke.olean MountedToomFlatMixedParentReturnBitsSmoke.lean
lake build +FactorizationAlgebra.ConductorCalibrationWitness
lake lean ConductorCalibrationWitnessSmoke.lean -- -t0 -DwarningAsError=true
lake build +FactorizationAlgebra.ConductorAffineRadicand
lake lean ConductorAffineRadicandSmoke.lean -- -t0 -DwarningAsError=true
lake build +FactorizationAlgebra.ConductorSelectedReady
# Original powered snapshots: literal residues 1 and 2, and both orientations.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorSelectedReadyFixture.olean ConductorSelectedReadyFixture.lean
lake build +FactorizationAlgebra.ConductorSelectedParser
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorSelectedParserFixture.olean ConductorSelectedParserFixture.lean
lake build +FactorizationAlgebra.ConductorSelectedPrefix
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorSelectedPrefixFixture.olean ConductorSelectedPrefixFixture.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/FactorizationAlgebra/ConductorLateNegative.olean FactorizationAlgebra/ConductorLateNegative.lean
# Verify the same powered false archive and the original next writer request.
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorLateNegativeFixture.olean ConductorLateNegativeFixture.lean
lake build +FactorizationAlgebra.ConductorHomogeneousNonpower
lake lean ConductorHomogeneousNonpowerSmoke.lean -- -t0 -DwarningAsError=true
# Kernel field checks and executable replay of the two literal controller packets.
lake build +FactorizationAlgebra.ConductorCyclotomicNonpower
lake lean ConductorCyclotomicNonpowerReplay.lean -- -t0 -DwarningAsError=true
lake build +FactorizationAlgebra.ConductorLocalizedRatio
lake lean ConductorLocalizedRatioSmoke.lean -- -t0 -DwarningAsError=true
lake build +FactorizationAlgebra.ConductorPrimePower
lake env lean -t0 -DwarningAsError=true ConductorPrimePowerSmoke.lean
lake build +FactorizationAlgebra.ConductorCompositumSieve
lake env lean -t0 -DwarningAsError=true ConductorCompositumSieveSmoke.lean
# Exact kernel tower checks; the executable packet replay is a separate check.
lake build +FactorizationAlgebra.ConductorActualCompositum
lake lean ConductorActualCompositumReplay.lean -- -t0 -DwarningAsError=true
# Closed kernel checks of the actual CM fields and carried conjugation.
lake build +FactorizationAlgebra.ConductorActualCM
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorActualCMKernelFixture.olean ConductorActualCMKernelFixture.lean
# Closed kernel checks at the actual supported oriented conductor prime.
lake build +FactorizationAlgebra.ConductorActualUnramified
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorActualUnramifiedKernelFixture.olean ConductorActualUnramifiedKernelFixture.lean
# Closed kernel checks on the actual degree-one oriented base and lifted Frobenius.
lake build +FactorizationAlgebra.ConductorOrientedDegreeOne
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorOrientedDegreeOneKernelFixture.olean ConductorOrientedDegreeOneKernelFixture.lean
# Kernel check of the actual degree-one prime recovering the original q139 orientation.
lake build +FactorizationAlgebra.ConductorRecoveredSite
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorRecoveredSiteKernelFixture.olean ConductorRecoveredSiteKernelFixture.lean
# Kernel checks on the cubic cyclotomic different and an actual prime above 3.
lake build +FactorizationAlgebra.ConductorCyclotomicDifferent
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorCyclotomicDifferentKernelFixture.olean ConductorCyclotomicDifferentKernelFixture.lean
# Kernel checks on proof-only normalization at both actual p17 input orientations.
lake build +FactorizationAlgebra.ConductorRadicandNormalization
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorRadicandNormalizationKernelFixture.olean ConductorRadicandNormalizationKernelFixture.lean
# Kernel checks on the actual relative different at both affine p17 orientations.
lake build +FactorizationAlgebra.ConductorRadicandDifferent
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorRadicandDifferentKernelFixture.olean ConductorRadicandDifferentKernelFixture.lean
# Kernel checks on the actual r-place different bound of the affine p17 packet.
lake build +FactorizationAlgebra.ConductorRadicandDifferentBudget
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorRadicandDifferentBudgetKernelFixture.olean ConductorRadicandDifferentBudgetKernelFixture.lean
# Kernel checks on the actual smaller radical different at p17 and at a wild 3-place.
lake build +FactorizationAlgebra.ConductorSmallRadicandDifferentBudget
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorSmallRadicandDifferentBudgetKernelFixture.olean ConductorSmallRadicandDifferentBudgetKernelFixture.lean
# Numeric kernel checks on the actual cubic cyclotomic base and relative normalization.
lake build +FactorizationAlgebra.ConductorFourFieldDiscriminant
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorFourFieldDiscriminantKernelFixture.olean ConductorFourFieldDiscriminantKernelFixture.lean
# Kernel check of the actual norm-25 cyclotomic prime-power contraction.
lake build +FactorizationAlgebra.ConductorPrimePowerRegroup
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorPrimePowerRegroupKernelFixture.olean ConductorPrimePowerRegroupKernelFixture.lean
# Kernel check of the signed first-power selection on actual rational prime powers.
lake build +FactorizationAlgebra.ConductorSignedAnnulus
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorSignedAnnulusKernelFixture.olean ConductorSignedAnnulusKernelFixture.lean
# Kernel check of exact synthetic rational endpoints for signed ramp arithmetic.
lake build +FactorizationAlgebra.ConductorRampError
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorRampErrorKernelFixture.olean ConductorRampErrorKernelFixture.lean
lake build +FactorizationAlgebra.ConductorAnnularError
lake env lean -t0 -DwarningAsError=true ConductorAnnularErrorSmoke.lean
lake env lean -t0 -DwarningAsError=true --run FirstMarkLaurentEnvelopeSmoke.lean
# Use Lake's module setup so the fixture can execute imported private IR.
lake lean ConductorCompactSupportSmoke.lean -- -t0 -DwarningAsError=true
# Closed kernel equalities against the actual represented conductor producers.
lake env lean -t0 -DwarningAsError=true ConductorPrimaryProductKernelFixture.lean
lake build +FactorizationAlgebra.ConductorRayComplement
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorRayComplementSparseKernelFixture.olean ConductorRayComplementSparseKernelFixture.lean
lake build +FactorizationAlgebra.ConductorRayDenominator
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorRayDenominatorKernelFixture.olean ConductorRayDenominatorKernelFixture.lean
lake build +FactorizationAlgebra.ConductorRayCrossRow
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorRayCrossRowKernelFixture.olean ConductorRayCrossRowKernelFixture.lean
lake build +FactorizationAlgebra.ConductorRayCrossKernel
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorRayCrossKernelFixture.olean ConductorRayCrossKernelFixture.lean
lake env lean -t0 -DwarningAsError=true ConductorHilbertMomentKernelFixture.lean
lake env lean -t0 -DwarningAsError=true ConductorHilbertCallerKernelFixture.lean
lake build +FactorizationAlgebra.ConductorClassCharacter
lake build +FactorizationAlgebra.ConductorClassProjector
lake build +FactorizationAlgebra.ConductorAnchoredProjector
lake build +FactorizationAlgebra.ConductorClassActionTrace
lake build +FactorizationAlgebra.ConductorRetainedSites
lake env lean -t0 -DwarningAsError=true ConductorClassCharacterKernelFixture.lean
lake env lean -t0 -DwarningAsError=true ConductorClassProjectorKernelFixture.lean
lake env lean -t0 -DwarningAsError=true ConductorAnchoredProjectorKernelFixture.lean
lake env lean -t0 -DwarningAsError=true ConductorClassActionTraceKernelFixture.lean
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorRetainedSitesKernelFixture.olean ConductorRetainedSitesKernelFixture.lean
lake build +FactorizationAlgebra.ConductorRayRetainedFinish
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorRayRetainedFinishKernelFixture.olean ConductorRayRetainedFinishKernelFixture.lean
lake build +FactorizationAlgebra.ConductorRayWorkingFinish
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorRayWorkingFinishKernelFixture.olean ConductorRayWorkingFinishKernelFixture.lean
lake build +FactorizationAlgebra.ConductorRayNormalizedLift
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/ConductorRayNormalizedLiftKernelFixture.olean ConductorRayNormalizedLiftKernelFixture.lean
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake build +FactorizationAlgebra.GuardedPrimaryDescendantF11
# Replay the actual smaller-child route and its native cut on the same initial digit.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/GuardedPrimaryDescendantF11.lean
lake build +FactorizationAlgebra.RetainedReachedNormPromiseF7
# Replay the full cyclic principal sum on the literal F7 marked norm.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedReachedNormPromiseF7.lean
lake build +FactorizationAlgebra.RetainedFirstNormPromiseF7
# Replay the real F7 first entry using only the supplied norm witness.
lake env lean -t0 -DwarningAsError=true FactorizationAlgebra/RetainedFirstNormPromiseF7.lean
# Replay later retained fixtures in import order before the aggregate audit.
while IFS= read -r fixture; do
  lake env lean -t0 -DwarningAsError=true -o ".lake/build/lib/lean/$fixture.olean" "$fixture.lean"
done <<'RETAINED_FIXTURES'
FactorizationAlgebra/RetainedSignedOuterReturnBankF7
RetainedDenseRefreshModF7
RetainedDenseRefreshMatrixF7
RetainedDenseRefreshKernelF7
RetainedDenseRefreshPivotF7
RetainedDenseRefreshColengthF7
RetainedDenseRefreshMarkedF7
RetainedDenseRefreshFinalF7
RetainedDenseOrbitRestartF7
FactorizationAlgebra/RetainedDenseN4WrapF7
FactorizationAlgebra/RetainedSignedOuterReturnPivotF7
FactorizationAlgebra/RetainedSignedOuterReturnSheetsF7
FactorizationAlgebra/RetainedTerminalRoundedDenominatorF7
FactorizationAlgebra/RetainedTerminalCorrectedBankF7
FactorizationAlgebra/RetainedTerminalReturnSeedF7
FactorizationAlgebra/RetainedSignedOuterDescentF7
FactorizationAlgebra/RetainedSignedOuterNativeF7
FactorizationAlgebra/RetainedTerminalDenseAggregateF7
FactorizationAlgebra/RetainedSignedOuterAdvanceF7
FactorizationAlgebra/RetainedReachedRootRefusalF7
RetainedDenseOrbitRestartProbeF7
RetainedDenseOrbitTargetF7
FactorizationAlgebra/RetainedDenseN4CentralF7
RetainedDenseOrbitAllGradesF7
RetainedMountedReachedFrameF7
FactorizationAlgebra/RetainedDenseAllGradesRefreshF7
RetainedMountedFirstFrameF7
FactorizationAlgebra/RetainedMountedReachedN4F7
RetainedQuotientReachedReceiveF7
RetainedMountedFirstSolveF7
FactorizationAlgebra/RetainedMountedOwnerNormalizeF5
FactorizationAlgebra/RetainedMountedOwnerNormalizeF7
RetainedMountedFirstContinueF7
FactorizationAlgebra/RetainedMountedOwnerWrapF5
FactorizationAlgebra/RetainedMountedOwnerWrapF7
RetainedReverseNormF7
FactorizationAlgebra/RetainedMountedOwnerTraverseF5
FactorizationAlgebra/RetainedMountedOwnerTraverseF7
RetainedFinishedFieldHandoffF7
FactorizationAlgebra/RetainedIssuedSelectedNormalF7
RetainedPrincipalKernelF7
FactorizationAlgebra/RetainedMountedFirstSharedF7
RetainedSemilinearFiltrationF7
FactorizationAlgebra/RetainedMountedOwnerSealF5
FactorizationAlgebra/RetainedMountedOwnerSealF7
RetainedAffineFieldExtensionF7
RetainedCoefficientFrobeniusF7
RetainedFinitePlaceFrobeniusF7
RetainedInfinityPlaceFrobeniusF8
RetainedDivisorFrobeniusF8
RetainedDivisorFrobeniusPeriodF8
RetainedDivisorFrobeniusDeckF8
RetainedScheduledAbsoluteFrobeniusF64
FactorizationAlgebra/RetainedIssuedFrobeniusFixedF7
RetainedMarkedCoefficientFrobeniusF7
RetainedMarkedNormCocycleF7
RetainedMarkedNormOrbitF7
FactorizationAlgebra/RetainedFixedCoverCoordinatesF7
FactorizationAlgebra/RetainedMountedFirstLiveF7
FactorizationAlgebra/RetainedMountedOwnerLoopF7
FactorizationAlgebra/RetainedMountedLiveCapF7
FactorizationAlgebra/RetainedMountedTerminalJoinF7
FactorizationAlgebra/RetainedMountedOuterInitialF7
FactorizationAlgebra/RetainedMountedS2JoinF7
FactorizationAlgebra/RetainedMountedNativeRouteF7
FactorizationAlgebra/RetainedMountedIndividualLiveF7
FactorizationAlgebra/RetainedMountedOwnerLiveF7
FactorizationAlgebra/RetainedIssuedLevelPairF7
RetainedSealedMarkedOrdersF7
RetainedSealedOrbitReadF7
RetainedIssuedPowerSplitF7
RetainedIssuedPowerPreflightF7
RetainedIssuedNormCheckF7
RetainedIssuedNormClearF7
FactorizationAlgebra/RetainedBottomPairNormalF7
RetainedTwistedLevelPairF8
RetainedScheduledSecondPairF8
FactorizationAlgebra/RetainedLevelPairBottomF7
RetainedLevelDeckOrbitF7
FactorizationAlgebra/RetainedLevelPairGradedF8
RetainedLevelSeparatedF8
FactorizationAlgebra/RetainedLevelPairWindowF7
RetainedIssuedFixedNormF7
FactorizationAlgebra/RetainedIssuedWindowNormF7
RetainedFirstWindowNormF7
FactorizationAlgebra/RetainedIssuedFiniteOrbitTransportF7
RetainedScheduledFieldF8
RetainedScheduledFirstWindowF7
FactorizationAlgebra/RetainedIssuedSignedOrbitF7
RetainedScheduledFirstOwnersF7
RetainedScheduledFirstSealF7
RetainedReachedWindowNormF7
RetainedPrimaryBinomialFieldF19
RetainedPrimaryFirstWindowF19
RetainedPrimaryPacketF19
RetainedPrimaryPacketF7Q5
RetainedPrimaryPairWindowF7Q5
RetainedPrimaryWindowChartF19
RetainedPrimaryAnchoredDriveF19
RetainedPrimaryPointwiseLiveF19
RetainedPrimaryFirstOwnersF19
RetainedPrimaryCoefficientHandoffF19
RetainedPrimaryReachedOwnerF19
RetainedPrimaryReachedFrameF19
RetainedPrimaryReachedDriveF19
RetainedPrimaryReachedNativeF5
RetainedReachedScalarAuthF19
RetainedPrimaryReachedDescentF19
RetainedPrimaryReachedAuxF19
RetainedPrimaryReachedCanonicalAuxF19
RetainedCoprimeAuxNormF7
RetainedReachedFixedDividendF7
RetainedReachedOrbitFromFiniteF7
RetainedScalarInfinityTransferF7
RetainedCanonicalLiveFiniteF7
RetainedIssuedLocalNormF19
RetainedPrimaryOwnerHistoryF19
RetainedPrimaryPlateauHistoryF19
RetainedPrimaryTerminalFixture
RetainedPrimaryTerminalHistoryF19
RetainedOriginCommonZeroFixture
RetainedPolynomialNormFormF7
RetainedFiniteExtensionNormF7
RetainedFixedPairPrincipalF7
RetainedSemilinearPrimeStepFixture
RETAINED_FIXTURES
lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/PublicSquarefreePadModeF2.olean PublicSquarefreePadModeF2.lean

lake build +FactorizationAlgebra.PublicSerialResidual

lake build +FactorizationAlgebra.PublicSerialNextLayer

lake build +FactorizationAlgebra.PublicSerialUnitTail

lake build +FactorizationAlgebra.PublicSerialSecondLayer

lake build +FactorizationAlgebra.PublicSerialResidualRows

lake build +FactorizationAlgebra.PublicSerialThirdAdmission

lake build +FactorizationAlgebra.PublicSerialResidualCross

lake build +FactorizationAlgebra.PublicSerialResidualContinue
lake build +FactorizationAlgebra.PublicSerialOddTag

lake build +FactorizationAlgebra.PublicSerialThirdContinue

lake env lean -t0 -DwarningAsError=true Audit.lean | tee "$audit"
python3 - "$audit" <<'PY'
import re
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = re.findall(r"^#print axioms ([\w.]+)$", Path("Audit.lean").read_text(), re.M)
reports = {}
lines = iter(Path(sys.argv[1]).read_text().splitlines())
for line in lines:
    # Lean can wrap the bracketed axiom list after a long theorem name.
    if " depends on axioms: [" in line and not line.endswith("]"):
        while not line.endswith("]"):
            continuation = next(lines, None)
            if continuation is None or not re.fullmatch(r"[ \t]+[\w., \t]*\]?", continuation):
                raise SystemExit(f"Invalid axiom audit continuation: {continuation!r}")
            line += " " + continuation.strip()
    match = re.fullmatch(r"'([\w.]+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
    if not match:
        raise SystemExit(f"Unrecognized axiom audit output: {line}")
    name, body = match.groups()
    if name in reports:
        raise SystemExit(f"Duplicate audit report: {name}")
    reports[name] = {ax.strip() for ax in (body or "").split(",") if ax.strip()}
if not expected or set(reports) != set(expected):
    raise SystemExit("Missing or unexpected axiom reports")
for name, axioms in reports.items():
    if extra := axioms - allowed:
        raise SystemExit(f"{name}: disallowed axioms {sorted(extra)}")
print(f"Axiom allowlist passed for {len(reports)} theorems.")
PY
