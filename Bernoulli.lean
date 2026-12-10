module

public import Bernoulli.Single
public import Bernoulli.Noncollision
public import Bernoulli.GeometricProbability
public import Bernoulli.GeometricNoncollision
public import Bernoulli.MixedNoncollision
public import Bernoulli.MixedProbability
public import Bernoulli.MixedEigenfunction
public import Bernoulli.PureBirthSemigroup
public import Bernoulli.PureBirthIndependence
public import Bernoulli.PureBirthTimes
public import Bernoulli.ScaleRegimes
public import Bernoulli.HarmonicPositivity
public import Bernoulli.SurvivalMass
public import Bernoulli.AdmissibleContours
public import Bernoulli.GeneralContours
public import Bernoulli.PhaseExponential
public import Bernoulli.StationaryRegimes
public import Bernoulli.StationaryDescentCircle
public import Bernoulli.LocalDescentRegimes
public import Bernoulli.SpliceRegimes
public import Bernoulli.EndpointRegimes
public import Bernoulli.Proposition211
public import Bernoulli.Proposition32
public import Bernoulli.Proposition33
public import Bernoulli.Proposition34
public import Bernoulli.GaussianTestIntegrability
public import Bernoulli.GaussianEndpointLaw
public import Bernoulli.GaussianFrequencyTail
public import Bernoulli.Proposition35
public import Bernoulli.Proposition36
public import Bernoulli.Lemma39Regimes
public import Bernoulli.Proposition310Paper
public import Bernoulli.Theorem113Small
public import Bernoulli.Theorem113Paper
public import Bernoulli.Proposition42Paper
public import Bernoulli.Theorem120Paper
public import Bernoulli.Corollary121Paper
public import Bernoulli.Lemma41
public import Bernoulli.SurvivalRatio
public import Bernoulli.Corollary213Paper
public import Bernoulli.HarmonicPolynomialMoments
public import Bernoulli.DiscreteDoobLaw
public import Bernoulli.DiscreteCorollary114
public import Bernoulli.SpatialDoobConsistency
public import Bernoulli.GrassmannMatrix
public import Bernoulli.AxiomAudit

#print axioms Bernoulli.one_step_eigenfunction
#print axioms Bernoulli.proposition_3_1
#print axioms Bernoulli.proposition_3_1_kernel
#print axioms Bernoulli.lemma_3_8

#print axioms Geometric.step_total
#print axioms Geometric.eigenfunction_summable_norm
#print axioms Geometric.one_step_eigenfunction
#print axioms Geometric.one_step_expectation
#print axioms Geometric.kernel_isMarkov

#print axioms Geometric.one_step_karlin_mcgregor
#print axioms Geometric.one_step_killed_probability

#print axioms Geometric.one_step_lemma_3_8

#print axioms FiniteCauchyBinet.determinant_comp
#print axioms WeightedPaths.full_hasSum_total
#print axioms Mixed.survives_iff_collision_rules
#print axioms Mixed.lemma_3_8

#print axioms WeightedPaths.weight_total
#print axioms Mixed.lemma_3_8_probability

#print axioms WeightedPaths.observable_hasSum
#print axioms Mixed.rho_history_summable_norm
#print axioms Mixed.proposition_3_1
#print axioms Mixed.proposition_3_1_paper

#print axioms PureBirth.generator_rho
#print axioms PureBirth.law_isProbabilityMeasure
#print axioms PureBirth.law_zero
#print axioms PureBirth.rho_integrable
#print axioms PureBirth.proposition_3_1
#print axioms PureBirth.kernel_eq_flow
#print axioms PureBirth.flow_hasDerivAt_zero
#print axioms PureBirth.generatorMatrix_apply
#print axioms PureBirth.kernel_comp_tsum
#print axioms PureBirth.kernel_ceiling_independent

#print axioms FiniteSemigroup.eq_exp
#print axioms FiniteSemigroup.poisson_hasSum
#print axioms MinorSemigroup.compound_exp
#print axioms ProductSemigroup.product_exp
#print axioms PureBirth.scanStep_hasSum
#print axioms PureBirth.killedLaw_isProbabilityMeasure
#print axioms PureBirth.survives_iff_all_real_times
#print axioms PureBirth.liftGenerator_eq_chamber
#print axioms PureBirth.skeleton_hasSum_bounded
#print axioms PureBirth.killed_eq_exp
#print axioms PureBirth.lemma_3_8
#print axioms PureBirth.lemma_3_8_probability
#print axioms PureBirth.killed_zero
#print axioms PureBirth.jointLaw_eq_pi
#print axioms PureBirth.joint_cylinder_factorization

#print axioms CollisionTail.Discrete.admissible
#print axioms Inhomogeneous.rhoPolynomial_eval
#print axioms Inhomogeneous.rho_iteratedDeriv_zero
#print axioms Inhomogeneous.h_eq_derivative_determinant
#print axioms Inhomogeneous.h_interlacing
#print axioms Inhomogeneous.h_pos
#print axioms CollisionTail.ScaleData.variance_lower_eventually
#print axioms CollisionTail.ScaleData.centre_sigma_comparison
#print axioms CollisionTail.ScaleData.sigma_tendsto
#print axioms CollisionTail.ScaleData.gamma_tendsto_zero
#print axioms CollisionTail.ScaleData.psiG_tendsto_zero
#print axioms CollisionTail.Discrete.deterministic_scales
#print axioms CollisionTail.Spatial.deterministic_scales
#print axioms CollisionTail.Discrete.sigma_sq_linear
#print axioms CollisionTail.Spatial.sigma_sq_linear
#print axioms CollisionTail.Discrete.meanIncrement_paper
#print axioms CollisionTail.Discrete.varianceIncrement_paper
#print axioms Mixed.killed_hasSum_survival
#print axioms PureBirth.killed_hasSum_survival
#print axioms Mixed.survivalProbability_bounds
#print axioms PureBirth.survivalProbability_bounds

#print axioms Contour.integral_poleProduct

#print axioms Contour.kernel_paper

#print axioms Contour.kernel_one

#print axioms Contour.kernel_eq_zero_of_lt

#print axioms Geometric.finite_rho_row

#print axioms Mixed.contour_step

#print axioms Mixed.proposition_2_1

#print axioms Mixed.proposition_2_1_probability

#print axioms Mixed.contour_independent

#print axioms Contour.hasSum_circleIntegral

#print axioms PureBirth.proposition_2_1

#print axioms PureBirth.contour_independent

#print axioms CollisionTail.Bounds.contourCenter_paper

#print axioms CollisionTail.Bounds.contourRadius_paper

#print axioms CollisionTail.Bounds.interval_inside

#print axioms CollisionTail.Bounds.closedDisk_halfplane

#print axioms CollisionTail.Discrete.denominator_ne_zero_of_re

#print axioms CollisionTail.Discrete.proposition_2_1_circle

#print axioms CollisionTail.Discrete.proposition_2_1

#print axioms CollisionTail.Spatial.proposition_2_1

#print axioms Contour.ClosedCurve.integral_eq_zero_of_primitive

#print axioms Contour.ClosedCurve.integral_eq_zero_of_differentiableOn

#print axioms Contour.compact_halfplane_disk

#print axioms Contour.ClosedCurve.integral_sub_zpow

#print axioms Contour.ClosedCurve.integral_poleProduct

#print axioms Contour.ClosedCurve.integral_rational_eq_circle

#print axioms Contour.ClosedCurve.kernel_eq_circle

#print axioms Contour.circleCurve_integral

#print axioms Contour.circleCurve_windingIndex

#print axioms CollisionTail.Spatial.admissibleCurve

#print axioms CollisionTail.Discrete.proposition_2_1_contour

#print axioms CollisionTail.Discrete.proposition_2_1_probability

#print axioms CollisionTail.Spatial.proposition_2_1_contour

#print axioms CollisionTail.Discrete.contour_independent

#print axioms CollisionTail.Spatial.contour_independent

#print axioms LogPhase.argument_slitPlane

#print axioms LogPhase.iteratedDeriv_phase

#print axioms LogPhase.jet_norm_bound

#print axioms CollisionTail.Spatial.phase_paper

#print axioms CollisionTail.Discrete.phase_paper

#print axioms CollisionTail.Spatial.phase_iteratedDeriv

#print axioms CollisionTail.Discrete.phase_iteratedDeriv

#print axioms CollisionTail.ScaleData.empirical_le_gamma_eventually

#print axioms CollisionTail.ScaleData.slope_bounds_eventually

#print axioms CollisionTail.ScaleData.slope_window_eventually

#print axioms CollisionTail.ScaleData.curvature_window

#print axioms CollisionTail.PhaseFamily.curvature_variation

#print axioms CollisionTail.PhaseFamily.proposition_2_3

#print axioms CollisionTail.Spatial.proposition_2_3

#print axioms CollisionTail.Discrete.proposition_2_3

#print axioms CollisionTail.Spatial.exp_phase

#print axioms CollisionTail.Discrete.exp_phase

#print axioms CollisionTail.Spatial.phaseJet_one_zero

#print axioms CollisionTail.Discrete.phaseJet_one_zero

#print axioms CollisionTail.Spatial.phaseJet_two_zero

#print axioms CollisionTail.Discrete.phaseJet_two_zero

#print axioms QuantitativeRoot.difference_bound

#print axioms QuantitativeRoot.injectiveOn_disk

#print axioms QuantitativeRoot.root_estimates

#print axioms QuantitativeRoot.exists_real_zero

#print axioms LogPhase.jet_im_ofReal

#print axioms CollisionTail.ScaleData.curvature_positive_eventually

#print axioms CollisionTail.ScaleData.newton_bound_eventually

#print axioms CollisionTail.ScaleData.newtonError_tendsto_zero

#print axioms Stationary.selectedZero_eq

#print axioms Stationary.normalized_eq_zero_of_not_unique

#print axioms Stationary.least_of_unique_disk

#print axioms CollisionTail.PhaseFamily.proposition_2_4

#print axioms CollisionTail.Spatial.proposition_2_4

#print axioms CollisionTail.Discrete.proposition_2_4

#print axioms CollisionTail.StationaryProperties.selected_small_eventually

#print axioms CollisionTail.StationaryProperties.shift_real_eventually

#print axioms CollisionTail.Spatial.stationaryPoint_real_eventually

#print axioms CollisionTail.Discrete.stationaryPoint_real_eventually

#print axioms Descent.segment_ordConnected

#print axioms Descent.ac_le_of_deriv_nonneg

#print axioms Descent.IsCurve.left_mono

#print axioms Descent.IsCurve.right_anti

#print axioms Descent.proposition_2_6

#print axioms Descent.proposition_2_6_both

#print axioms Descent.proposition_2_6_left_only

#print axioms Descent.proposition_2_6_right_only

#print axioms Descent.circle_injective

#print axioms Descent.circle_image

#print axioms Descent.distanceSq_eq_normSq

#print axioms Descent.atom_real_circle

#print axioms Descent.atom_real_hasDerivAt

#print axioms Descent.phase_real_hasDerivAt

#print axioms Descent.phase_real_contDiffAt

#print axioms Descent.circle_isCurve

#print axioms CollisionTail.Bounds.shift_bounds

#print axioms CollisionTail.Spatial.descentDomain_base

#print axioms CollisionTail.Discrete.descentDomain_base

#print axioms CollisionTail.Spatial.proposition_2_7

#print axioms CollisionTail.Discrete.proposition_2_7

#print axioms CollisionTail.Spatial.stationary_circle_eventually

#print axioms CollisionTail.Discrete.stationary_circle_eventually

#print axioms LocalDescent.oddOrder_finite

#print axioms LocalDescent.oddOrder_infinite

#print axioms LocalDescent.oddOrder_minimal

#print axioms LocalDescent.oddOrder_pos

#print axioms LocalDescent.coefficient_complex

#print axioms LocalDescent.correction_of_order

#print axioms LocalDescent.correction_of_infinite_order

#print axioms LocalDescent.curve_of_order

#print axioms LocalDescent.curve_of_infinite_order

#print axioms LocalDescent.correction_hasDerivAt

#print axioms LocalDescent.correction_contDiff

#print axioms LocalDescent.curve_contDiff

#print axioms LocalDescent.curve_hasDerivAt

#print axioms LocalDescent.curve_injective

#print axioms LocalDescent.curve_zero

#print axioms LocalDescent.coefficient_bound

#print axioms LocalDescent.polynomial_bounds

#print axioms LocalDescent.correction_bounds

#print axioms LocalDescent.first_remainder

#print axioms LocalDescent.height_hasDerivAt

#print axioms LocalDescent.height_error

#print axioms LocalDescent.curve_distance

#print axioms LocalDescent.curve_isCurve

#print axioms CollisionTail.PhaseFamily.proposition_2_8

#print axioms CollisionTail.Spatial.proposition_2_8

#print axioms CollisionTail.Discrete.proposition_2_8

#print axioms CollisionTail.LocalDescentProperties.threshold

#print axioms Splice.center_of_order

#print axioms Splice.center_of_infinite_order

#print axioms Splice.correction_even

#print axioms Splice.join_pos

#print axioms Splice.join_neg

#print axioms Splice.circle_separation

#print axioms Splice.patch_eq_clamp

#print axioms Splice.patch_continuous

#print axioms Splice.patch_AC

#print axioms Splice.scaled_angle

#print axioms Splice.curve_continuous

#print axioms Splice.curve_injective

#print axioms Splice.curve_endpoints

#print axioms Splice.curve_isCurve

#print axioms Contour.twoPiece_integral

#print axioms Contour.affine_segment_integral

#print axioms Splice.closedCurve_integral

#print axioms Splice.blue_integral_eq_short

#print axioms Splice.circle_full_integral

#print axioms Splice.integral_eq_circle

#print axioms Splice.closedCurve_trace

#print axioms Splice.long_trace

#print axioms Splice.trace_eq_source

#print axioms CollisionTail.Spatial.spliceAnalyticData

#print axioms CollisionTail.Discrete.spliceAnalyticData

#print axioms CollisionTail.Bounds.spliceAngle_pos

#print axioms Splice.circle_norm_le

#print axioms Splice.smallAngleData

#print axioms Splice.circle_inv_integral_outside

#print axioms CollisionTail.SpliceAnalyticData.certificate

#print axioms CollisionTail.corollary_2_9

#print axioms CollisionTail.Spatial.corollary_2_9

#print axioms CollisionTail.Discrete.corollary_2_9

#print axioms CollisionTail.SpliceProperties.threshold

#print axioms CollisionTail.SpliceCertificate.admissibleCurve

#print axioms EndpointReduction.longParams_eq

#print axioms EndpointReduction.longParams_compact

#print axioms EndpointReduction.interior_bound

#print axioms EndpointReduction.closed_bound

#print axioms EndpointReduction.envelope_bound

#print axioms EndpointReduction.greatest_of_bound

#print axioms LogPhase.argument_ne_zero

#print axioms CollisionTail.Spatial.exp_spatialLog_of_avoids

#print axioms CollisionTail.Spatial.exp_phase_on_domain

#print axioms CollisionTail.Discrete.exp_temporalLog_on_domain

#print axioms CollisionTail.Discrete.exp_phase_on_domain

#print axioms CollisionTail.SpliceCertificate.rho_ne_zero

#print axioms CollisionTail.Spatial.phaseWeight_continuousOn

#print axioms CollisionTail.Discrete.phaseWeight_continuousOn

#print axioms EndpointReduction.logModulus_zero

#print axioms EndpointReduction.logModulus_eq_phase

#print axioms EndpointReduction.logModulus_le

#print axioms EndpointReduction.certificate

#print axioms EndpointReduction.Certificate.real_max

#print axioms CollisionTail.SpliceCertificate.interior_in_domain

#print axioms CollisionTail.SpliceCertificate.interior_in_segment

#print axioms CollisionTail.SpliceCertificate.endpoint_reduction

#print axioms CollisionTail.SpliceCertificate.longTrace_in_trace

#print axioms CollisionTail.SpliceCertificate.closed_in_domain_of_endpoint

#print axioms CollisionTail.Spatial.lemma_2_10_certificate

#print axioms CollisionTail.Spatial.lemma_2_10

#print axioms CollisionTail.Discrete.lemma_2_10

#print axioms CollisionTail.Discrete.lemma_2_10_regular

#print axioms CollisionTail.Spatial.lemma_2_10_eventually

#print axioms CollisionTail.Discrete.lemma_2_10_eventually

#print axioms CollisionTail.Spatial.proposition_2_11

#print axioms CollisionTail.Discrete.proposition_2_11

#print axioms CollisionTail.Spatial.proposition_3_2

#print axioms CollisionTail.Discrete.proposition_3_2

#print axioms CollisionTail.Discrete.proposition_3_3

#print axioms CollisionTail.Spatial.proposition_3_3

#print axioms CollisionTail.Spatial.proposition_3_4_183_paper

#print axioms CollisionTail.Spatial.proposition_3_4_184_paper

#print axioms CollisionTail.Discrete.proposition_3_4_183_paper

#print axioms CollisionTail.Discrete.proposition_3_4_184_paper

#print axioms CollisionTail.GaussianModel.proposition_3_5

#print axioms CollisionTail.Spatial.proposition_3_5

#print axioms CollisionTail.Discrete.proposition_3_5

#print axioms CollisionTail.Spatial.proposition_3_6_events

#print axioms CollisionTail.Discrete.proposition_3_6_events

#print axioms Inhomogeneous.lemma_3_9

#print axioms CollisionTail.Spatial.lemma_3_9

#print axioms CollisionTail.Discrete.lemma_3_9

#print axioms CollisionTail.KarlinMcGregorModel.proposition_3_10

#print axioms CollisionTail.Spatial.proposition_3_10_paper

#print axioms CollisionTail.Discrete.proposition_3_10_paper

#print axioms CollisionTail.gaussianCollisionConstant_pos

#print axioms CollisionTail.gaussianCollisionConstant_two

#print axioms CollisionTail.Spatial.collision_tail_integral

#print axioms CollisionTail.Discrete.collision_tail_integral

#print axioms CollisionTail.Spatial.theorem_1_13_of_le_two

#print axioms CollisionTail.Discrete.theorem_1_13_of_le_two

#print axioms CollisionTail.gaussianCollisionConstant_eq_collisionConstant

#print axioms CollisionTail.gaussian_vandermonde_integral

#print axioms CollisionTail.Spatial.theorem_1_13_paper

#print axioms CollisionTail.Discrete.theorem_1_13_paper

#print axioms CollisionTail.goeMeasure_probability

#print axioms CollisionTail.KarlinMcGregorModel.conditionedExpectationReal_eq_cond_integral

#print axioms CollisionTail.Spatial.proposition_4_2_paper

#print axioms CollisionTail.Discrete.proposition_4_2_paper

#print axioms CollisionTail.Spatial.theorem_1_20_paper

#print axioms CollisionTail.Discrete.theorem_1_20_paper

#print axioms CollisionTail.Spatial.corollary_1_21_paper

#print axioms CollisionTail.Discrete.corollary_1_21_paper

#print axioms CollisionTail.Spatial.lemma_4_1_paper

#print axioms CollisionTail.Discrete.lemma_4_1_paper

#print axioms CollisionTail.Spatial.survival_ratio_tendsto

#print axioms CollisionTail.Discrete.survival_ratio_tendsto

#print axioms CollisionTail.Spatial.corollary_2_13_paper

#print axioms CollisionTail.Discrete.corollary_2_13_paper

#print axioms CollisionTail.Discrete.geometricPolynomialMoment_succ

#print axioms CollisionTail.Discrete.killedStep_h_hasSum

#print axioms CollisionTail.Discrete.killed_h_hasSum

#print axioms CollisionTail.Discrete.doobPathLaw_endpoint

#print axioms CollisionTail.Discrete.doobPathLaw_integral

#print axioms CollisionTail.Discrete.corollary_1_14_paper

#print axioms CollisionTail.Discrete.doobPathLaw_consistent

#print axioms CollisionTail.Spatial.killed_h_hasSum

#print axioms CollisionTail.Spatial.corollary_1_14_paper

#print axioms CollisionTail.Spatial.doobMeasure_consistent
