import PrimeFieldFactorization
#print axioms PrimeFieldLedger.integerScaledRows
#print axioms PrimeFieldLedger.strictBelowSevenNumerator
#print axioms PrimeFieldLedger.sumCubes_le_cubeSum
#print axioms PrimeFieldLedger.cubicChainCharge
#print axioms Factorization.CoefficientPooling.distinct_nodup
#print axioms Factorization.CoefficientPooling.mem_pool_iff
#print axioms Factorization.CoefficientPooling.pool_length_le
#print axioms Factorization.CoefficientPooling.equal_pooled_tests_implies_eq
#print axioms PrimeFieldLedger.integerScaledMonomial
#print axioms Factorization.CoefficientPooling.mem_distinct
#print axioms Factorization.CoefficientPooling.length_distinct_le
#print axioms PrimeFieldFactorization.WitnessScan.scan_first
#print axioms PrimeFieldFactorization.WitnessScan.scan_sound
#print axioms PrimeFieldFactorization.WitnessScan.scan_none
#print axioms PrimeFieldFactorization.WitnessScan.scan_cost
#print axioms PrimeFieldFactorization.WitnessScan.bounded_scan

open PrimeFieldFactorization.WitnessScan in
example : scan (fun n => decide (n = 3)) (List.range 4) = (some 3, 4) := by decide

open PrimeFieldFactorization.WitnessScan in
example : scan (fun n => decide (n = 5)) (List.range 4) = (none, 4) := by decide
#print axioms PrimeFieldTapeLedger.log2_succ_pow_le
#print axioms PrimeFieldTapeLedger.polynomialInputComposition
#print axioms PrimeFieldTapeLedger.execute_add
#print axioms PrimeFieldTapeLedger.ChargedSegment.join
#print axioms PrimeFieldTapeLedger.StagePlan.toSegment
#print axioms PrimeFieldTapeLedger.StagePlan.simulate
#print axioms PrimeFieldFactorization.ConductorScan.test_correct
#print axioms PrimeFieldFactorization.ConductorScan.one_pass
#print axioms PrimeFieldFactorization.ConductorScan.arithmeticGate_valuationOne
#print axioms PrimeFieldFactorization.ConductorScan.hit_count
#print axioms PrimeFieldTapeLedger.RowPlan.toStagePlan
#print axioms PrimeFieldTapeLedger.dyadicRow_rounding
#print axioms PrimeFieldTapeLedger.Fits.total_le
#print axioms PrimeFieldTapeLedger.sourceBudget_polyCap
#print axioms PrimeFieldTapeLedger.RowPlan.simulateThreeRows
#print axioms PrimeFieldTapeLedger.rationalLossGate
#print axioms PrimeFieldTapeLedger.ChargedSegment.raiseBudget
#print axioms PrimeFieldFactorization.ConductorScan.charge_le
#print axioms PrimeFieldFactorization.ConductorScan.scanBill_le_count_mul
#print axioms PrimeFieldFactorization.ConductorScan.one_pass_paid
#print axioms PrimeFieldFactorization.ConductorScan.meteredTest_eq
#print axioms PrimeFieldFactorization.ConductorScan.meteredScan_eq
#print axioms PrimeFieldFactorization.ConductorScan.meteredConductor_eq
#print axioms PrimeFieldTapeLedger.ConductorFlagTape.one_local
#print axioms PrimeFieldTapeLedger.ConductorFlagTape.output_arity
#print axioms PrimeFieldTapeLedger.ConductorFlagTape.first_hit
#print axioms PrimeFieldTapeLedger.ConductorFlagTape.exhausted
#print axioms PrimeFieldTapeLedger.ConductorFlagTape.Heads.execute_refines
#print axioms PrimeFieldTapeLedger.ConductorFlagTape.observe_agrees
#print axioms PrimeFieldTapeLedger.ConductorFlagTape.conductor_first_hit
#print axioms PrimeFieldTapeLedger.ConductorFlagTape.Heads.liftSegment
#print axioms PrimeFieldTapeLedger.ConductorFlagTape.first_hit_actual
#print axioms PrimeFieldTapeLedger.ConductorFlagTape.first_hit_setup
#print axioms PrimeFieldTapeLedger.ConductorFlagTape.exhausted_setup
