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

/-! These guards make the build fail if any unfinished proof or additional axiom
enters the finite-time results or the collision-tail theorem's foundations. -/

/-- info: 'Bernoulli.one_step_eigenfunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bernoulli.one_step_eigenfunction

/-- info: 'Bernoulli.proposition_3_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bernoulli.proposition_3_1

/-- info: 'Bernoulli.proposition_3_1_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bernoulli.proposition_3_1_kernel

/-- info: 'Bernoulli.lemma_3_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bernoulli.lemma_3_8

/-- info: 'Geometric.step_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Geometric.step_total

/-- info: 'Geometric.eigenfunction_summable_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Geometric.eigenfunction_summable_norm

/-- info: 'Geometric.one_step_eigenfunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Geometric.one_step_eigenfunction

/-- info: 'Geometric.one_step_expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Geometric.one_step_expectation

/-- info: 'Geometric.kernel_isMarkov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Geometric.kernel_isMarkov

/-- info: 'Geometric.one_step_karlin_mcgregor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Geometric.one_step_karlin_mcgregor

/-- info: 'Geometric.one_step_killed_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Geometric.one_step_killed_probability

/-- info: 'Geometric.one_step_lemma_3_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Geometric.one_step_lemma_3_8

/-- info: 'FiniteCauchyBinet.determinant_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FiniteCauchyBinet.determinant_comp

/-- info: 'WeightedPaths.full_hasSum_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeightedPaths.full_hasSum_total

/-- info: 'Mixed.survives_iff_collision_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mixed.survives_iff_collision_rules

/-- info: 'Mixed.lemma_3_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mixed.lemma_3_8

/-- info: 'WeightedPaths.weight_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeightedPaths.weight_total

/-- info: 'Mixed.lemma_3_8_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mixed.lemma_3_8_probability

/-- info: 'WeightedPaths.observable_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeightedPaths.observable_hasSum

/-- info: 'Mixed.rho_history_summable_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mixed.rho_history_summable_norm

/-- info: 'Mixed.proposition_3_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mixed.proposition_3_1

/-- info: 'Mixed.proposition_3_1_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mixed.proposition_3_1_paper

/-- info: 'PureBirth.generator_rho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.generator_rho

/-- info: 'PureBirth.law_isProbabilityMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.law_isProbabilityMeasure

/-- info: 'PureBirth.law_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.law_zero

/-- info: 'PureBirth.rho_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.rho_integrable

/-- info: 'PureBirth.proposition_3_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.proposition_3_1

/-- info: 'PureBirth.kernel_eq_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.kernel_eq_flow

/-- info: 'PureBirth.flow_hasDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.flow_hasDerivAt_zero

/-- info: 'PureBirth.generatorMatrix_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.generatorMatrix_apply

/-- info: 'PureBirth.kernel_comp_tsum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.kernel_comp_tsum

/-- info: 'PureBirth.kernel_ceiling_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.kernel_ceiling_independent

/-- info: 'FiniteSemigroup.eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FiniteSemigroup.eq_exp

/-- info: 'FiniteSemigroup.poisson_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FiniteSemigroup.poisson_hasSum

/-- info: 'MinorSemigroup.compound_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinorSemigroup.compound_exp

/-- info: 'ProductSemigroup.product_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ProductSemigroup.product_exp

/-- info: 'PureBirth.scanStep_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.scanStep_hasSum

/-- info: 'PureBirth.killedLaw_isProbabilityMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.killedLaw_isProbabilityMeasure

/-- info: 'PureBirth.survives_iff_all_real_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.survives_iff_all_real_times

/-- info: 'PureBirth.liftGenerator_eq_chamber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.liftGenerator_eq_chamber

/-- info: 'PureBirth.skeleton_hasSum_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.skeleton_hasSum_bounded

/-- info: 'PureBirth.killed_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.killed_eq_exp

/-- info: 'PureBirth.lemma_3_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.lemma_3_8

/-- info: 'PureBirth.lemma_3_8_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.lemma_3_8_probability

/-- info: 'PureBirth.killed_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.killed_zero

/-- info: 'PureBirth.jointLaw_eq_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.jointLaw_eq_pi

/-- info: 'PureBirth.joint_cylinder_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.joint_cylinder_factorization

/-- info: 'CollisionTail.Discrete.admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.admissible

/-- info: 'Inhomogeneous.rhoPolynomial_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inhomogeneous.rhoPolynomial_eval

/-- info: 'Inhomogeneous.rho_iteratedDeriv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inhomogeneous.rho_iteratedDeriv_zero

/-- info: 'Inhomogeneous.h_eq_derivative_determinant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inhomogeneous.h_eq_derivative_determinant

/-- info: 'Inhomogeneous.h_interlacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inhomogeneous.h_interlacing

/-- info: 'Inhomogeneous.h_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inhomogeneous.h_pos

/-- info: 'CollisionTail.ScaleData.variance_lower_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.ScaleData.variance_lower_eventually

/-- info: 'CollisionTail.ScaleData.centre_sigma_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.ScaleData.centre_sigma_comparison

/-- info: 'CollisionTail.ScaleData.sigma_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.ScaleData.sigma_tendsto

/-- info: 'CollisionTail.ScaleData.gamma_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.ScaleData.gamma_tendsto_zero

/-- info: 'CollisionTail.ScaleData.psiG_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.ScaleData.psiG_tendsto_zero

/-- info: 'CollisionTail.Discrete.deterministic_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.deterministic_scales

/-- info: 'CollisionTail.Spatial.deterministic_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.deterministic_scales

/-- info: 'CollisionTail.Discrete.sigma_sq_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.sigma_sq_linear

/-- info: 'CollisionTail.Spatial.sigma_sq_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.sigma_sq_linear

/-- info: 'CollisionTail.Discrete.meanIncrement_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.meanIncrement_paper

/-- info: 'CollisionTail.Discrete.varianceIncrement_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.varianceIncrement_paper

/-- info: 'Mixed.killed_hasSum_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mixed.killed_hasSum_survival

/-- info: 'PureBirth.killed_hasSum_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.killed_hasSum_survival

/-- info: 'Mixed.survivalProbability_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mixed.survivalProbability_bounds

/-- info: 'PureBirth.survivalProbability_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.survivalProbability_bounds

/-- info: 'Contour.integral_poleProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.integral_poleProduct

/-- info: 'Contour.kernel_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.kernel_paper

/-- info: 'Contour.kernel_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.kernel_one

/-- info: 'Contour.kernel_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.kernel_eq_zero_of_lt

/-- info: 'Geometric.finite_rho_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Geometric.finite_rho_row

/-- info: 'Mixed.contour_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mixed.contour_step

/-- info: 'Mixed.proposition_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mixed.proposition_2_1

/-- info: 'Mixed.proposition_2_1_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mixed.proposition_2_1_probability

/-- info: 'Mixed.contour_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mixed.contour_independent

/-- info: 'Contour.hasSum_circleIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.hasSum_circleIntegral

/-- info: 'PureBirth.proposition_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.proposition_2_1

/-- info: 'PureBirth.contour_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PureBirth.contour_independent

/-- info: 'CollisionTail.Bounds.contourCenter_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Bounds.contourCenter_paper

/-- info: 'CollisionTail.Bounds.contourRadius_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Bounds.contourRadius_paper

/-- info: 'CollisionTail.Bounds.interval_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Bounds.interval_inside

/-- info: 'CollisionTail.Bounds.closedDisk_halfplane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Bounds.closedDisk_halfplane

/-- info: 'CollisionTail.Discrete.denominator_ne_zero_of_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.denominator_ne_zero_of_re

/-- info: 'CollisionTail.Discrete.proposition_2_1_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.proposition_2_1_circle

/-- info: 'CollisionTail.Discrete.proposition_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.proposition_2_1

/-- info: 'CollisionTail.Spatial.proposition_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.proposition_2_1

/-- info: 'Contour.ClosedCurve.integral_eq_zero_of_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.ClosedCurve.integral_eq_zero_of_primitive

/-- info: 'Contour.ClosedCurve.integral_eq_zero_of_differentiableOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.ClosedCurve.integral_eq_zero_of_differentiableOn

/-- info: 'Contour.compact_halfplane_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.compact_halfplane_disk

/-- info: 'Contour.ClosedCurve.integral_sub_zpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.ClosedCurve.integral_sub_zpow

/-- info: 'Contour.ClosedCurve.integral_poleProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.ClosedCurve.integral_poleProduct

/-- info: 'Contour.ClosedCurve.integral_rational_eq_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.ClosedCurve.integral_rational_eq_circle

/-- info: 'Contour.ClosedCurve.kernel_eq_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.ClosedCurve.kernel_eq_circle

/-- info: 'Contour.circleCurve_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.circleCurve_integral

/-- info: 'Contour.circleCurve_windingIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.circleCurve_windingIndex

/-- info: 'CollisionTail.Spatial.admissibleCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.admissibleCurve

/-- info: 'CollisionTail.Discrete.proposition_2_1_contour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.proposition_2_1_contour

/-- info: 'CollisionTail.Discrete.proposition_2_1_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.proposition_2_1_probability

/-- info: 'CollisionTail.Spatial.proposition_2_1_contour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.proposition_2_1_contour

/-- info: 'CollisionTail.Discrete.contour_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.contour_independent

/-- info: 'CollisionTail.Spatial.contour_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.contour_independent

/-- info: 'LogPhase.argument_slitPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LogPhase.argument_slitPlane

/-- info: 'LogPhase.iteratedDeriv_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LogPhase.iteratedDeriv_phase

/-- info: 'LogPhase.jet_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LogPhase.jet_norm_bound

/-- info: 'CollisionTail.Spatial.phase_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.phase_paper

/-- info: 'CollisionTail.Discrete.phase_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.phase_paper

/-- info: 'CollisionTail.Spatial.phase_iteratedDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.phase_iteratedDeriv

/-- info: 'CollisionTail.Discrete.phase_iteratedDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.phase_iteratedDeriv

/-- info: 'CollisionTail.ScaleData.empirical_le_gamma_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.ScaleData.empirical_le_gamma_eventually

/-- info: 'CollisionTail.ScaleData.slope_bounds_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.ScaleData.slope_bounds_eventually

/-- info: 'CollisionTail.ScaleData.slope_window_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.ScaleData.slope_window_eventually

/-- info: 'CollisionTail.ScaleData.curvature_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.ScaleData.curvature_window

/-- info: 'CollisionTail.PhaseFamily.curvature_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.PhaseFamily.curvature_variation

/-- info: 'CollisionTail.PhaseFamily.proposition_2_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.PhaseFamily.proposition_2_3

/-- info: 'CollisionTail.Spatial.proposition_2_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.proposition_2_3

/-- info: 'CollisionTail.Discrete.proposition_2_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.proposition_2_3

/-- info: 'CollisionTail.Spatial.exp_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.exp_phase

/-- info: 'CollisionTail.Discrete.exp_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.exp_phase

/-- info: 'CollisionTail.Spatial.phaseJet_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.phaseJet_one_zero

/-- info: 'CollisionTail.Discrete.phaseJet_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.phaseJet_one_zero

/-- info: 'CollisionTail.Spatial.phaseJet_two_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.phaseJet_two_zero

/-- info: 'CollisionTail.Discrete.phaseJet_two_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.phaseJet_two_zero

/-- info: 'QuantitativeRoot.difference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantitativeRoot.difference_bound

/-- info: 'QuantitativeRoot.injectiveOn_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantitativeRoot.injectiveOn_disk

/-- info: 'QuantitativeRoot.root_estimates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantitativeRoot.root_estimates

/-- info: 'QuantitativeRoot.exists_real_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms QuantitativeRoot.exists_real_zero

/-- info: 'LogPhase.jet_im_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LogPhase.jet_im_ofReal

/-- info: 'CollisionTail.ScaleData.curvature_positive_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.ScaleData.curvature_positive_eventually

/-- info: 'CollisionTail.ScaleData.newton_bound_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.ScaleData.newton_bound_eventually

/-- info: 'CollisionTail.ScaleData.newtonError_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.ScaleData.newtonError_tendsto_zero

/-- info: 'Stationary.selectedZero_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Stationary.selectedZero_eq

/-- info: 'Stationary.normalized_eq_zero_of_not_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Stationary.normalized_eq_zero_of_not_unique

/-- info: 'Stationary.least_of_unique_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Stationary.least_of_unique_disk

/-- info: 'CollisionTail.PhaseFamily.proposition_2_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.PhaseFamily.proposition_2_4

/-- info: 'CollisionTail.Spatial.proposition_2_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.proposition_2_4

/-- info: 'CollisionTail.Discrete.proposition_2_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.proposition_2_4

/-- info: 'CollisionTail.StationaryProperties.selected_small_eventually' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.StationaryProperties.selected_small_eventually

/-- info: 'CollisionTail.StationaryProperties.shift_real_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.StationaryProperties.shift_real_eventually

/-- info: 'CollisionTail.Spatial.stationaryPoint_real_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.stationaryPoint_real_eventually

/-- info: 'CollisionTail.Discrete.stationaryPoint_real_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.stationaryPoint_real_eventually

/-- info: 'Descent.segment_ordConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.segment_ordConnected

/-- info: 'Descent.ac_le_of_deriv_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.ac_le_of_deriv_nonneg

/-- info: 'Descent.IsCurve.left_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.IsCurve.left_mono

/-- info: 'Descent.IsCurve.right_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.IsCurve.right_anti

/-- info: 'Descent.proposition_2_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.proposition_2_6

/-- info: 'Descent.proposition_2_6_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.proposition_2_6_both

/-- info: 'Descent.proposition_2_6_left_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.proposition_2_6_left_only

/-- info: 'Descent.proposition_2_6_right_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.proposition_2_6_right_only

/-- info: 'Descent.circle_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.circle_injective

/-- info: 'Descent.circle_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.circle_image

/-- info: 'Descent.distanceSq_eq_normSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.distanceSq_eq_normSq

/-- info: 'Descent.atom_real_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.atom_real_circle

/-- info: 'Descent.atom_real_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.atom_real_hasDerivAt

/-- info: 'Descent.phase_real_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.phase_real_hasDerivAt

/-- info: 'Descent.phase_real_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.phase_real_contDiffAt

/-- info: 'Descent.circle_isCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Descent.circle_isCurve

/-- info: 'CollisionTail.Bounds.shift_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Bounds.shift_bounds

/-- info: 'CollisionTail.Spatial.descentDomain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.descentDomain_base

/-- info: 'CollisionTail.Discrete.descentDomain_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.descentDomain_base

/-- info: 'CollisionTail.Spatial.proposition_2_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.proposition_2_7

/-- info: 'CollisionTail.Discrete.proposition_2_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.proposition_2_7

/-- info: 'CollisionTail.Spatial.stationary_circle_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.stationary_circle_eventually

/-- info: 'CollisionTail.Discrete.stationary_circle_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.stationary_circle_eventually

/-- info: 'LocalDescent.oddOrder_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.oddOrder_finite

/-- info: 'LocalDescent.oddOrder_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.oddOrder_infinite

/-- info: 'LocalDescent.oddOrder_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.oddOrder_minimal

/-- info: 'LocalDescent.oddOrder_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.oddOrder_pos

/-- info: 'LocalDescent.coefficient_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.coefficient_complex

/-- info: 'LocalDescent.correction_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.correction_of_order

/-- info: 'LocalDescent.correction_of_infinite_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.correction_of_infinite_order

/-- info: 'LocalDescent.curve_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.curve_of_order

/-- info: 'LocalDescent.curve_of_infinite_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.curve_of_infinite_order

/-- info: 'LocalDescent.correction_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.correction_hasDerivAt

/-- info: 'LocalDescent.correction_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.correction_contDiff

/-- info: 'LocalDescent.curve_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.curve_contDiff

/-- info: 'LocalDescent.curve_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.curve_hasDerivAt

/-- info: 'LocalDescent.curve_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.curve_injective

/-- info: 'LocalDescent.curve_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.curve_zero

/-- info: 'LocalDescent.coefficient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.coefficient_bound

/-- info: 'LocalDescent.polynomial_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.polynomial_bounds

/-- info: 'LocalDescent.correction_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.correction_bounds

/-- info: 'LocalDescent.first_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.first_remainder

/-- info: 'LocalDescent.height_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.height_hasDerivAt

/-- info: 'LocalDescent.height_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.height_error

/-- info: 'LocalDescent.curve_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.curve_distance

/-- info: 'LocalDescent.curve_isCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LocalDescent.curve_isCurve

/-- info: 'CollisionTail.PhaseFamily.proposition_2_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.PhaseFamily.proposition_2_8

/-- info: 'CollisionTail.Spatial.proposition_2_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.proposition_2_8

/-- info: 'CollisionTail.Discrete.proposition_2_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.proposition_2_8

/-- info: 'CollisionTail.LocalDescentProperties.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.LocalDescentProperties.threshold

/-- info: 'Splice.center_of_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.center_of_order

/-- info: 'Splice.center_of_infinite_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.center_of_infinite_order

/-- info: 'Splice.correction_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.correction_even

/-- info: 'Splice.join_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.join_pos

/-- info: 'Splice.join_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.join_neg

/-- info: 'Splice.circle_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.circle_separation

/-- info: 'Splice.patch_eq_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.patch_eq_clamp

/-- info: 'Splice.patch_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.patch_continuous

/-- info: 'Splice.patch_AC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.patch_AC

/-- info: 'Splice.scaled_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.scaled_angle

/-- info: 'Splice.curve_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.curve_continuous

/-- info: 'Splice.curve_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.curve_injective

/-- info: 'Splice.curve_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.curve_endpoints

/-- info: 'Splice.curve_isCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.curve_isCurve

/-- info: 'Contour.twoPiece_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.twoPiece_integral

/-- info: 'Contour.affine_segment_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Contour.affine_segment_integral

/-- info: 'Splice.closedCurve_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.closedCurve_integral

/-- info: 'Splice.blue_integral_eq_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.blue_integral_eq_short

/-- info: 'Splice.circle_full_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.circle_full_integral

/-- info: 'Splice.integral_eq_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.integral_eq_circle

/-- info: 'Splice.closedCurve_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.closedCurve_trace

/-- info: 'Splice.long_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.long_trace

/-- info: 'Splice.trace_eq_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.trace_eq_source

/-- info: 'CollisionTail.Spatial.spliceAnalyticData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.spliceAnalyticData

/-- info: 'CollisionTail.Discrete.spliceAnalyticData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.spliceAnalyticData

/-- info: 'CollisionTail.Bounds.spliceAngle_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Bounds.spliceAngle_pos

/-- info: 'Splice.circle_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.circle_norm_le

/-- info: 'Splice.smallAngleData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.smallAngleData

/-- info: 'Splice.circle_inv_integral_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Splice.circle_inv_integral_outside

/-- info: 'CollisionTail.SpliceAnalyticData.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.SpliceAnalyticData.certificate

/-- info: 'CollisionTail.corollary_2_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.corollary_2_9

/-- info: 'CollisionTail.Spatial.corollary_2_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.corollary_2_9

/-- info: 'CollisionTail.Discrete.corollary_2_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.corollary_2_9

/-- info: 'CollisionTail.SpliceProperties.threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.SpliceProperties.threshold

/-- info: 'CollisionTail.SpliceCertificate.admissibleCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.SpliceCertificate.admissibleCurve

/-- info: 'EndpointReduction.longParams_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EndpointReduction.longParams_eq

/-- info: 'EndpointReduction.longParams_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EndpointReduction.longParams_compact

/-- info: 'EndpointReduction.interior_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EndpointReduction.interior_bound

/-- info: 'EndpointReduction.closed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EndpointReduction.closed_bound

/-- info: 'EndpointReduction.envelope_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EndpointReduction.envelope_bound

/-- info: 'EndpointReduction.greatest_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EndpointReduction.greatest_of_bound

/-- info: 'LogPhase.argument_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LogPhase.argument_ne_zero

/-- info: 'CollisionTail.Spatial.exp_spatialLog_of_avoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.exp_spatialLog_of_avoids

/-- info: 'CollisionTail.Spatial.exp_phase_on_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.exp_phase_on_domain

/-- info: 'CollisionTail.Discrete.exp_temporalLog_on_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.exp_temporalLog_on_domain

/-- info: 'CollisionTail.Discrete.exp_phase_on_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.exp_phase_on_domain

/-- info: 'CollisionTail.SpliceCertificate.rho_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.SpliceCertificate.rho_ne_zero

/-- info: 'CollisionTail.Spatial.phaseWeight_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.phaseWeight_continuousOn

/-- info: 'CollisionTail.Discrete.phaseWeight_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.phaseWeight_continuousOn

/-- info: 'EndpointReduction.logModulus_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EndpointReduction.logModulus_zero

/-- info: 'EndpointReduction.logModulus_eq_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EndpointReduction.logModulus_eq_phase

/-- info: 'EndpointReduction.logModulus_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EndpointReduction.logModulus_le

/-- info: 'EndpointReduction.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EndpointReduction.certificate

/-- info: 'EndpointReduction.Certificate.real_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EndpointReduction.Certificate.real_max

/-- info: 'CollisionTail.SpliceCertificate.interior_in_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.SpliceCertificate.interior_in_domain

/-- info: 'CollisionTail.SpliceCertificate.interior_in_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.SpliceCertificate.interior_in_segment

/-- info: 'CollisionTail.SpliceCertificate.endpoint_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.SpliceCertificate.endpoint_reduction

/-- info: 'CollisionTail.SpliceCertificate.longTrace_in_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.SpliceCertificate.longTrace_in_trace

/-- info: 'CollisionTail.SpliceCertificate.closed_in_domain_of_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.SpliceCertificate.closed_in_domain_of_endpoint

/-- info: 'CollisionTail.Spatial.lemma_2_10_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.lemma_2_10_certificate

/-- info: 'CollisionTail.Spatial.lemma_2_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.lemma_2_10

/-- info: 'CollisionTail.Discrete.lemma_2_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.lemma_2_10

/-- info: 'CollisionTail.Discrete.lemma_2_10_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.lemma_2_10_regular

/-- info: 'CollisionTail.Spatial.lemma_2_10_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.lemma_2_10_eventually

/-- info: 'CollisionTail.Discrete.lemma_2_10_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.lemma_2_10_eventually

/-- info: 'Saddle.phase_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.phase_remainder

/-- info: 'Saddle.curve_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.curve_remainder

/-- info: 'CollisionTail.PhaseFamily.saddleProperties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.PhaseFamily.saddleProperties

/-- info: 'Saddle.cutoff_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.cutoff_cube

/-- info: 'Saddle.endpoint_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.endpoint_decay

/-- info: 'CollisionTail.Spatial.complementDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.complementDecay

/-- info: 'CollisionTail.Discrete.complementDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.complementDecay

/-- info: 'Saddle.gaussian_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.gaussian_error

/-- info: 'Saddle.integrand_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.integrand_error

/-- info: 'Saddle.absMoment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.absMoment_eq

/-- info: 'Saddle.gaussian_even_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.gaussian_even_moment

/-- info: 'Saddle.gaussian_odd_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.gaussian_odd_moment

/-- info: 'Saddle.gaussian_truncation_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.gaussian_truncation_error

/-- info: 'Saddle.local_gaussian_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.local_gaussian_error

/-- info: 'Inhomogeneous.rho_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inhomogeneous.rho_taylor

/-- info: 'Saddle.local_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.local_taylor

/-- info: 'Saddle.local_eta_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.local_eta_expansion

/-- info: 'Saddle.localMoment_gaussian_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.localMoment_gaussian_error

/-- info: 'Saddle.split_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.split_integral

/-- info: 'Saddle.complementaryIntegral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.complementaryIntegral_bound

/-- info: 'Saddle.tailIntegral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.tailIntegral_bound

/-- info: 'CollisionTail.decoupling_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.decoupling_geometry

/-- info: 'Saddle.spliced_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.spliced_decomposition

/-- info: 'CollisionTail.DecouplingModel.expansion_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.DecouplingModel.expansion_identity

/-- info: 'CollisionTail.DecouplingModel.decoupling_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.DecouplingModel.decoupling_estimate

/-- info: 'CollisionTail.Spatial.curvatureReplacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.curvatureReplacement

/-- info: 'CollisionTail.Discrete.curvatureReplacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.curvatureReplacement

/-- info: 'Saddle.curvature_power_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.curvature_power_error

/-- info: 'Saddle.gaussianLocalMoment_even_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saddle.gaussianLocalMoment_even_factor

/-- info: 'CollisionTail.DecouplingModel.coefficient_curvature_estimates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.DecouplingModel.coefficient_curvature_estimates

/-- info: 'CollisionTail.DecouplingModel.coefficient_estimates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.DecouplingModel.coefficient_estimates

/-- info: 'CollisionTail.decouplingExponent_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.decouplingExponent_eq

/-- info: 'CollisionTail.selectedZero_spec_of_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.selectedZero_spec_of_critical

/-- info: 'CollisionTail.DecouplingModel.proposition_2_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.DecouplingModel.proposition_2_11

/-- info: 'CollisionTail.Spatial.proposition_2_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Spatial.proposition_2_11

/-- info: 'CollisionTail.Discrete.proposition_2_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CollisionTail.Discrete.proposition_2_11

/-- info: 'CollisionTail.rho_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.rho_ofReal

/-- info: 'CollisionTail.realRho_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.realRho_pos

/-- info: 'CollisionTail.realRho_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.realRho_monotone

/-- info: 'CollisionTail.realRho_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.realRho_antitone

/-- info: 'CollisionTail.rho_markov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.rho_markov

/-- info: 'CollisionTail.ScaleData.gamma_lower_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.gamma_lower_eventually

/-- info: 'CollisionTail.ScaleData.gamma_sq_sigma_sq_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.gamma_sq_sigma_sq_eventually

/-- info: 'CollisionTail.ScaleData.intrinsicWidth_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.intrinsicWidth_tendsto

/-- info: 'CollisionTail.ScaleData.boundary_rounding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.boundary_rounding

/-- info: 'CollisionTail.localization_boundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.localization_boundaries

/-- info: 'CollisionTail.PhaseFamily.linear_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.PhaseFamily.linear_remainder

/-- info: 'CollisionTail.chernoff_quadratic_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chernoff_quadratic_upper

/-- info: 'CollisionTail.chernoff_quadratic_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chernoff_quadratic_lower

/-- info: 'CollisionTail.Bounds.small_in_spectralDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Bounds.small_in_spectralDisk

/-- info: 'CollisionTail.LocalizationModel.phase_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.LocalizationModel.phase_quotient

/-- info: 'CollisionTail.localization_prefactor_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.localization_prefactor_bound

/-- info: 'CollisionTail.LocalizationModel.upper_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.LocalizationModel.upper_tail_bound

/-- info: 'CollisionTail.LocalizationModel.lower_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.LocalizationModel.lower_tail_bound

/-- info: 'CollisionTail.LocalizationModel.phase_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.LocalizationModel.phase_decay

/-- info: 'CollisionTail.localization_event_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.localization_event_subset

/-- info: 'CollisionTail.outside_window_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.outside_window_subset

/-- info: 'CollisionTail.LocalizationModel.one_time_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.LocalizationModel.one_time_localization

/-- info: 'CollisionTail.Spatial.proposition_3_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_3_2

/-- info: 'CollisionTail.Discrete.proposition_3_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_3_2

/-- info: 'CollisionTail.summable_exp_of_sigma_sq_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.summable_exp_of_sigma_sq_linear

/-- info: 'CollisionTail.ae_eventually_of_summable_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ae_eventually_of_summable_real

/-- info: 'CollisionTail.ae_eventually_of_exp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ae_eventually_of_exp_bound

/-- info: 'CollisionTail.HasEndpointLaws.probability_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.HasEndpointLaws.probability_eq

/-- info: 'CollisionTail.ScaleData.sigma_sq_mean_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.sigma_sq_mean_lower

/-- info: 'CollisionTail.Discrete.sigma_sq_time_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.sigma_sq_time_lower

/-- info: 'CollisionTail.Spatial.sigma_sq_time_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.sigma_sq_time_lower

/-- info: 'CollisionTail.nnreal_nat_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.nnreal_nat_tendsto

/-- info: 'CollisionTail.Discrete.proposition_3_3_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_3_3_ae

/-- info: 'CollisionTail.ScaleData.gamma_antitone_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.gamma_antitone_eventually

/-- info: 'CollisionTail.ScaleData.gamma_mul_sigma_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.gamma_mul_sigma_tendsto

/-- info: 'CollisionTail.Spatial.centre_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.centre_monotone

/-- info: 'CollisionTail.Spatial.sigma_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.sigma_sq

/-- info: 'CollisionTail.Spatial.sigma_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.sigma_monotone

/-- info: 'CollisionTail.Spatial.unit_centre_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.unit_centre_bound

/-- info: 'CollisionTail.Spatial.unit_variance_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.unit_variance_bound

/-- info: 'CollisionTail.realRho_doubling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.realRho_doubling

/-- info: 'CollisionTail.Spatial.unit_birth_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.unit_birth_tail

/-- info: 'CollisionTail.unit_increment_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.unit_increment_bound

/-- info: 'CollisionTail.Spatial.unit_localization_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.unit_localization_eventually

/-- info: 'CollisionTail.UnitLocalizationCertificate.interpolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.UnitLocalizationCertificate.interpolate

/-- info: 'CollisionTail.two_pow_ceil_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.two_pow_ceil_bound

/-- info: 'CollisionTail.unit_increment_exp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.unit_increment_exp_bound

/-- info: 'CollisionTail.Spatial.proposition_3_3_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_3_3_ae

/-- info: 'CollisionTail.probability_one_of_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.probability_one_of_ae

/-- info: 'CollisionTail.Discrete.proposition_3_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_3_3

/-- info: 'CollisionTail.Spatial.proposition_3_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_3_3

/-- info: 'CollisionTail.log_one_add_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.log_one_add_lower

/-- info: 'CollisionTail.rpow_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.rpow_le_exp

/-- info: 'CollisionTail.rho_exponential_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.rho_exponential_lower

/-- info: 'CollisionTail.Bounds.momentRadius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Bounds.momentRadius_pos

/-- info: 'CollisionTail.Bounds.momentRadius_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Bounds.momentRadius_lt

/-- info: 'CollisionTail.Bounds.momentRadius_le_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Bounds.momentRadius_le_L

/-- info: 'CollisionTail.Bounds.momentRadius_mul_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Bounds.momentRadius_mul_U

/-- info: 'CollisionTail.inverse_one_add_exp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.inverse_one_add_exp_bound

/-- info: 'CollisionTail.Discrete.multiplier_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.multiplier_norm_bound

/-- info: 'CollisionTail.Discrete.spectral_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.spectral_norm_bound

/-- info: 'CollisionTail.InverseRateMomentModel.realRho_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.InverseRateMomentModel.realRho_integrable

/-- info: 'CollisionTail.InverseRateMomentModel.centeredRho_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.InverseRateMomentModel.centeredRho_integrable

/-- info: 'CollisionTail.InverseRateMomentModel.centeredRho_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.InverseRateMomentModel.centeredRho_integral_le

/-- info: 'CollisionTail.InverseRateMomentModel.exp_centered_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.InverseRateMomentModel.exp_centered_le

/-- info: 'CollisionTail.InverseRateMomentModel.normalizedSlope_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.InverseRateMomentModel.normalizedSlope_nonneg

/-- info: 'CollisionTail.InverseRateMomentModel.normalized_exp_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.InverseRateMomentModel.normalized_exp_moment

/-- info: 'CollisionTail.InverseRateMomentModel.moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.InverseRateMomentModel.moments

/-- info: 'CollisionTail.InverseRateMomentModel.normalized_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.InverseRateMomentModel.normalized_moments

/-- info: 'CollisionTail.StationaryProperties.shift_le_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.StationaryProperties.shift_le_slope

/-- info: 'CollisionTail.stationary_normalized_domination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.stationary_normalized_domination

/-- info: 'CollisionTail.stationaryVector_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.stationaryVector_apply

/-- info: 'CollisionTail.StationaryProperties.vector_real_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.StationaryProperties.vector_real_eventually

/-- info: 'CollisionTail.euclidean_rpow_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.euclidean_rpow_le_sum

/-- info: 'CollisionTail.HasCoordinateLaws.pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.HasCoordinateLaws.pi

/-- info: 'CollisionTail.HasCoordinateLaws.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.HasCoordinateLaws.integrable

/-- info: 'CollisionTail.HasCoordinateLaws.integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.HasCoordinateLaws.integral

/-- info: 'CollisionTail.window_moment_domination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.window_moment_domination

/-- info: 'CollisionTail.stationary_window_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.stationary_window_moments

/-- info: 'CollisionTail.Spatial.phase_first_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.phase_first_norm

/-- info: 'CollisionTail.Discrete.phase_first_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.phase_first_norm

/-- info: 'CollisionTail.InverseRateMomentModel.coordinate_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.InverseRateMomentModel.coordinate_moments

/-- info: 'CollisionTail.Spatial.proposition_3_4_183' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_3_4_183

/-- info: 'CollisionTail.Discrete.proposition_3_4_183' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_3_4_183

/-- info: 'CollisionTail.one_add_clock_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.one_add_clock_lower

/-- info: 'CollisionTail.Spatial.proposition_3_4_184' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_3_4_184

/-- info: 'CollisionTail.Discrete.proposition_3_4_184' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_3_4_184

/-- info: 'CollisionTail.Spatial.proposition_3_4_183_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_3_4_183_paper

/-- info: 'CollisionTail.Discrete.proposition_3_4_183_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_3_4_183_paper

/-- info: 'CollisionTail.Spatial.proposition_3_4_184_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_3_4_184_paper

/-- info: 'CollisionTail.Discrete.proposition_3_4_184_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_3_4_184_paper

/-- info: 'CollisionTail.PhaseFamily.quadratic_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.PhaseFamily.quadratic_remainder

/-- info: 'CollisionTail.PhaseProperties.quadratic_remainder_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.PhaseProperties.quadratic_remainder_eventually

/-- info: 'CollisionTail.StationaryCertificate.shift_slope_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.StationaryCertificate.shift_slope_error

/-- info: 'CollisionTail.exp_sub_exp_le_halfplane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.exp_sub_exp_le_halfplane

/-- info: 'CollisionTail.imaginarySpectral_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.imaginarySpectral_norm

/-- info: 'CollisionTail.imaginarySpectral_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.imaginarySpectral_re

/-- info: 'CollisionTail.imaginary_quadratic_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.imaginary_quadratic_re

/-- info: 'CollisionTail.characteristic_exponent_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.characteristic_exponent_error_bound

/-- info: 'CollisionTail.CharacteristicModel.spectral_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.CharacteristicModel.spectral_ne_zero

/-- info: 'CollisionTail.CharacteristicModel.weight_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.CharacteristicModel.weight_integrable

/-- info: 'CollisionTail.CharacteristicModel.weight_expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.CharacteristicModel.weight_expectation

/-- info: 'CollisionTail.CharacteristicModel.weight_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.CharacteristicModel.weight_phase

/-- info: 'CollisionTail.imaginary_linear_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.imaginary_linear_re

/-- info: 'CollisionTail.imaginary_linear_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.imaginary_linear_norm

/-- info: 'CollisionTail.gaussian_exponent_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussian_exponent_comparison

/-- info: 'CollisionTail.imaginary_terminal_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.imaginary_terminal_norm

/-- info: 'CollisionTail.imaginary_terminal_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.imaginary_terminal_error

/-- info: 'CollisionTail.exceptional_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.exceptional_integral_bound

/-- info: 'CollisionTail.StationaryProperties.shift_slope_error_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.StationaryProperties.shift_slope_error_eventually

/-- info: 'CollisionTail.CharacteristicModel.window_weight_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.CharacteristicModel.window_weight_comparison

/-- info: 'CollisionTail.imaginarySpectral_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.imaginarySpectral_im

/-- info: 'CollisionTail.imaginary_terminal_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.imaginary_terminal_sq

/-- info: 'CollisionTail.rho_imaginary_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.rho_imaginary_sq_bound

/-- info: 'CollisionTail.imaginary_multiplier_inverse_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.imaginary_multiplier_inverse_sq_bound

/-- info: 'CollisionTail.Discrete.spectral_inverse_sq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.spectral_inverse_sq_bound

/-- info: 'CollisionTail.InverseRateMomentModel.coordinate_le_mean_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.InverseRateMomentModel.coordinate_le_mean_slope

/-- info: 'CollisionTail.InverseRateMomentModel.imaginary_square_domination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.InverseRateMomentModel.imaginary_square_domination

/-- info: 'CollisionTail.InverseRateMomentModel.imaginary_square_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.InverseRateMomentModel.imaginary_square_moment

/-- info: 'CollisionTail.characteristic_integral_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.characteristic_integral_comparison

/-- info: 'CollisionTail.ScaleData.gaussianLogScale_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.gaussianLogScale_tendsto

/-- info: 'CollisionTail.ScaleData.gaussianLogScale_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.gaussianLogScale_upper

/-- info: 'CollisionTail.ScaleData.gaussianLogScale_pos_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.gaussianLogScale_pos_eventually

/-- info: 'CollisionTail.ScaleData.gaussianLogScale_power_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.gaussianLogScale_power_gamma

/-- info: 'CollisionTail.rpow_le_one_add_higher' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.rpow_le_one_add_higher

/-- info: 'CollisionTail.GaussianTest.window_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianTest.window_integrable

/-- info: 'CollisionTail.Spatial.gaussianTest_integrable_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.gaussianTest_integrable_eventually

/-- info: 'CollisionTail.Discrete.gaussianTest_integrable_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.gaussianTest_integrable_eventually

/-- info: 'CollisionTail.GaussianModel.normalized_slope_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.normalized_slope_moments

/-- info: 'CollisionTail.GaussianModel.weight_square_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.weight_square_moment

/-- info: 'CollisionTail.GaussianModel.shift_error_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.shift_error_moment

/-- info: 'CollisionTail.rhoErrorConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.rhoErrorConstant_nonneg

/-- info: 'CollisionTail.rho_sub_one_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.rho_sub_one_bound

/-- info: 'CollisionTail.GaussianModel.oscillation_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.oscillation_norm

/-- info: 'CollisionTail.GaussianModel.gaussianOscillation_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.gaussianOscillation_norm

/-- info: 'CollisionTail.GaussianModel.oscillation_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.oscillation_integrable

/-- info: 'CollisionTail.GaussianModel.gaussianOscillation_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.gaussianOscillation_integrable

/-- info: 'CollisionTail.GaussianModel.gaussianOscillation_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.gaussianOscillation_integral

/-- info: 'CollisionTail.GaussianModel.window_comparison_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.window_comparison_integral

/-- info: 'CollisionTail.ScaleData.exp_le_gamma_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.exp_le_gamma_eventually

/-- info: 'CollisionTail.GaussianModel.exceptional_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.exceptional_probability

/-- info: 'CollisionTail.gaussian_characteristic_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussian_characteristic_normalize

/-- info: 'CollisionTail.GaussianModel.characteristic_norm_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.characteristic_norm_le_one

/-- info: 'CollisionTail.GaussianModel.characteristic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.characteristic_bound

/-- info: 'CollisionTail.GaussianModel.fixed_frequency_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.fixed_frequency_admissible

/-- info: 'CollisionTail.GaussianModel.characteristic_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.characteristic_compact

/-- info: 'CollisionTail.Spatial.one_particle_characteristic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.one_particle_characteristic_bound

/-- info: 'CollisionTail.Discrete.one_particle_characteristic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.one_particle_characteristic_bound

/-- info: 'CollisionTail.ScaleData.logScale_power_sigma_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.logScale_power_sigma_inv

/-- info: 'CollisionTail.ScaleData.gaussianFrequency_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.gaussianFrequency_one_le

/-- info: 'CollisionTail.ScaleData.gaussianFrequency_pow_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.gaussianFrequency_pow_sigma

/-- info: 'CollisionTail.ScaleData.gaussianFrequency_sq_sqrt_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.gaussianFrequency_sq_sqrt_gamma

/-- info: 'CollisionTail.ScaleData.logScale_sublinear_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.logScale_sublinear_exp

/-- info: 'CollisionTail.GaussianModel.growing_frequency_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.growing_frequency_admissible

/-- info: 'CollisionTail.GaussianModel.growing_prefactor_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.growing_prefactor_vanish

/-- info: 'CollisionTail.GaussianModel.characteristic_growing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.characteristic_growing

/-- info: 'CollisionTail.norm_prod_sub_prod_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.norm_prod_sub_prod_le_sum

/-- info: 'CollisionTail.GaussianModel.jointCharacteristic_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.jointCharacteristic_eq_prod

/-- info: 'CollisionTail.GaussianModel.gaussian_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.gaussian_prod

/-- info: 'CollisionTail.GaussianModel.joint_characteristic_growing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.joint_characteristic_growing

/-- info: 'CollisionTail.GaussianModel.joint_characteristic_growing_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.joint_characteristic_growing_ball

/-- info: 'CollisionTail.polynomial_tail_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.polynomial_tail_pointwise

/-- info: 'CollisionTail.GaussianTest.tail_integrable_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianTest.tail_integrable_bound

/-- info: 'CollisionTail.GaussianTest.cutoff_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianTest.cutoff_error_bound

/-- info: 'CollisionTail.gaussian_radial_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussian_radial_integrable

/-- info: 'CollisionTail.standardGaussianDensity_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.standardGaussianDensity_pos

/-- info: 'CollisionTail.standardGaussianDensity_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.standardGaussianDensity_continuous

/-- info: 'CollisionTail.standardGaussianDensity_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.standardGaussianDensity_integrable

/-- info: 'CollisionTail.standardGaussianDensity_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.standardGaussianDensity_integral

/-- info: 'CollisionTail.standardGaussianMeasure_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.standardGaussianMeasure_probability

/-- info: 'CollisionTail.integral_standardGaussianMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.integral_standardGaussianMeasure

/-- info: 'CollisionTail.standardGaussianMeasure_charFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.standardGaussianMeasure_charFun

/-- info: 'CollisionTail.standardGaussianMeasure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.standardGaussianMeasure_eq

/-- info: 'CollisionTail.standardGaussian_norm_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.standardGaussian_norm_moment

/-- info: 'CollisionTail.GaussianTest.gaussian_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianTest.gaussian_integrable

/-- info: 'CollisionTail.physicalCutoff_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.physicalCutoff_nonneg

/-- info: 'CollisionTail.physicalCutoff_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.physicalCutoff_le_one

/-- info: 'CollisionTail.physicalCutoff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.physicalCutoff_one

/-- info: 'CollisionTail.physicalCutoff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.physicalCutoff_zero

/-- info: 'CollisionTail.physicalCutoff_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.physicalCutoff_continuous

/-- info: 'CollisionTail.physicalCutoff_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.physicalCutoff_lipschitz

/-- info: 'CollisionTail.GaussianTest.cutoff_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianTest.cutoff_norm_bound

/-- info: 'CollisionTail.GaussianTest.cutoff_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianTest.cutoff_lipschitz

/-- info: 'CollisionTail.gaussianSmooth_integrand_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianSmooth_integrand_integrable

/-- info: 'CollisionTail.gaussianSmooth_norm_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianSmooth_norm_bound

/-- info: 'CollisionTail.gaussianSmooth_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianSmooth_lipschitz

/-- info: 'CollisionTail.gaussianSmooth_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianSmooth_continuous

/-- info: 'CollisionTail.gaussianSmooth_pointwise_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianSmooth_pointwise_error

/-- info: 'CollisionTail.gaussianSmooth_expectation_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianSmooth_expectation_error

/-- info: 'CollisionTail.fourierSmoother_expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.fourierSmoother_expectation

/-- info: 'CollisionTail.fourierSmoother_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.fourierSmoother_comparison

/-- info: 'CollisionTail.GaussianModel.vectorLaw_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.vectorLaw_probability

/-- info: 'CollisionTail.GaussianModel.vectorLaw_charFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.vectorLaw_charFun

/-- info: 'CollisionTail.GaussianModel.vectorLaw_charFun_growing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.vectorLaw_charFun_growing

/-- info: 'CollisionTail.gaussian_frequency_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussian_frequency_tail_bound

/-- info: 'CollisionTail.gaussianKernel_norm_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianKernel_norm_le_one

/-- info: 'CollisionTail.gaussianSmooth_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianSmooth_density

/-- info: 'CollisionTail.gaussianKernel_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianKernel_character

/-- info: 'CollisionTail.gaussianKernelAverage_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianKernelAverage_character

/-- info: 'CollisionTail.gaussianKernelAverage_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianKernelAverage_norm

/-- info: 'CollisionTail.gaussianKernelAverage_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianKernelAverage_comparison

/-- info: 'CollisionTail.gaussianSmooth_expectation_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianSmooth_expectation_kernel

/-- info: 'CollisionTail.gaussianSmooth_expectation_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianSmooth_expectation_comparison

/-- info: 'CollisionTail.quantitative_gaussian_smoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.quantitative_gaussian_smoothing

/-- info: 'CollisionTail.gaussian_exp_quarter_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussian_exp_quarter_integrable

/-- info: 'CollisionTail.gaussian_frequency_exponential_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussian_frequency_exponential_bound

/-- info: 'CollisionTail.compact_gaussian_L1_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.compact_gaussian_L1_bound

/-- info: 'CollisionTail.GaussianModel.productLaw_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.productLaw_probability

/-- info: 'CollisionTail.GaussianModel.productWindow_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.productWindow_measurable

/-- info: 'CollisionTail.GaussianModel.windowVectorLaw_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.windowVectorLaw_finite

/-- info: 'CollisionTail.GaussianModel.windowVectorLaw_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.windowVectorLaw_integral

/-- info: 'CollisionTail.GaussianModel.window_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.window_moment

/-- info: 'CollisionTail.GaussianModel.productWindow_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.productWindow_bad

/-- info: 'CollisionTail.GaussianModel.cutoff_complement_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.cutoff_complement_bound

/-- info: 'CollisionTail.gaussianCutoffRadius_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCutoffRadius_one_le

/-- info: 'CollisionTail.gaussianCutoffRadius_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCutoffRadius_growth

/-- info: 'CollisionTail.gaussianWidth_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianWidth_pos

/-- info: 'CollisionTail.gaussianWidth_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianWidth_jacobian

/-- info: 'CollisionTail.gaussianWidth_frequency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianWidth_frequency

/-- info: 'CollisionTail.GaussianTest.cutoff_scale_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianTest.cutoff_scale_bound

/-- info: 'CollisionTail.ScaleData.log_exp_gamma_le_psi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.log_exp_gamma_le_psi

/-- info: 'CollisionTail.ScaleData.log_exp_decay_le_psi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.log_exp_decay_le_psi

/-- info: 'CollisionTail.GaussianTest.cutoff_smoothing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianTest.cutoff_smoothing_bound

/-- info: 'CollisionTail.GaussianModel.cutoff_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.cutoff_comparison

/-- info: 'CollisionTail.GaussianTest.integrable_of_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianTest.integrable_of_moment

/-- info: 'CollisionTail.GaussianTest.cutoff_integral_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianTest.cutoff_integral_error

/-- info: 'CollisionTail.GaussianModel.windowVectorLaw_integrable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.windowVectorLaw_integrable_iff

/-- info: 'CollisionTail.norm_chain_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.norm_chain_four

/-- info: 'CollisionTail.GaussianModel.proposition_3_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.proposition_3_5

/-- info: 'CollisionTail.Spatial.proposition_3_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_3_5

/-- info: 'CollisionTail.Discrete.proposition_3_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_3_5


/-- info: 'CollisionTail.Spatial.phaseJet_endpoint_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.phaseJet_endpoint_succ

/-- info: 'CollisionTail.Discrete.phaseJet_endpoint_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.phaseJet_endpoint_succ

/-- info: 'CollisionTail.Spatial.phaseJet_endpoint_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.phaseJet_endpoint_strictMono

/-- info: 'CollisionTail.Discrete.phaseJet_endpoint_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.phaseJet_endpoint_strictMono

/-- info: 'CollisionTail.PhaseFamily.ordering_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.PhaseFamily.ordering_interval

/-- info: 'CollisionTail.PhaseFamily.stationary_order_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.PhaseFamily.stationary_order_eventually

/-- info: 'CollisionTail.Spatial.stationary_order_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.stationary_order_eventually

/-- info: 'CollisionTail.Discrete.stationary_order_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.stationary_order_eventually

/-- info: 'CollisionTail.Spatial.proposition_3_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_3_6

/-- info: 'CollisionTail.Discrete.proposition_3_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_3_6

/-- info: 'CollisionTail.Spatial.proposition_3_6_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_3_6_events

/-- info: 'CollisionTail.Discrete.proposition_3_6_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_3_6_events

/-- info: 'Inhomogeneous.rho_derivative_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inhomogeneous.rho_derivative_eq_zero

/-- info: 'Inhomogeneous.rho_derivative_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inhomogeneous.rho_derivative_taylor

/-- info: 'Inhomogeneous.rho_weighted_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inhomogeneous.rho_weighted_taylor

/-- info: 'FiniteDeterminantExpansion.product_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteDeterminantExpansion.product_expand

/-- info: 'FiniteDeterminantExpansion.symmetrization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteDeterminantExpansion.symmetrization

/-- info: 'FiniteDeterminantExpansion.normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteDeterminantExpansion.normalization

/-- info: 'FiniteDeterminantExpansion.tsum_bounded_tuples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteDeterminantExpansion.tsum_bounded_tuples

/-- info: 'Inhomogeneous.lemma_3_9_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inhomogeneous.lemma_3_9_finite

/-- info: 'Inhomogeneous.expansionTerm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inhomogeneous.expansionTerm_eq_zero

/-- info: 'Inhomogeneous.expansion_sum_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inhomogeneous.expansion_sum_finite

/-- info: 'Inhomogeneous.lemma_3_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inhomogeneous.lemma_3_9

/-- info: 'CollisionTail.DecouplingModel.lemma_3_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.lemma_3_9

/-- info: 'CollisionTail.Spatial.lemma_3_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.lemma_3_9

/-- info: 'CollisionTail.Discrete.lemma_3_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.lemma_3_9


/-- info: 'CollisionTail.collisionDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.collisionDegree

/-- info: 'CollisionTail.strictMono_fin_nat_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.strictMono_fin_nat_lower

/-- info: 'CollisionTail.injective_sum_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.injective_sum_lower

/-- info: 'CollisionTail.injective_sum_eq_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.injective_sum_eq_degree

/-- info: 'CollisionTail.expansionTerm_zero_of_repeated_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.expansionTerm_zero_of_repeated_degree

/-- info: 'CollisionTail.parityDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.parityDegree

/-- info: 'CollisionTail.contributing_degree_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.contributing_degree_lower

/-- info: 'CollisionTail.leading_family_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.leading_family_classification

/-- info: 'CollisionTail.norm_product_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.norm_product_le

/-- info: 'CollisionTail.norm_product_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.norm_product_error

/-- info: 'CollisionTail.norm_determinant_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.norm_determinant_le

/-- info: 'CollisionTail.norm_determinant_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.norm_determinant_error

/-- info: 'CollisionTail.PolynomialGaussianTest.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.PolynomialGaussianTest.one

/-- info: 'CollisionTail.PolynomialGaussianTest.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.PolynomialGaussianTest.mul

/-- info: 'CollisionTail.PolynomialGaussianTest.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.PolynomialGaussianTest.prod

/-- info: 'CollisionTail.PolynomialGaussianTest.of_bounded_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.PolynomialGaussianTest.of_bounded_lipschitz

/-- info: 'CollisionTail.PolynomialGaussianTest.gaussianTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.PolynomialGaussianTest.gaussianTest

/-- info: 'CollisionTail.vandermonde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.vandermonde

/-- info: 'CollisionTail.positiveGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.positiveGap

/-- info: 'CollisionTail.positiveGap_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.positiveGap_test

/-- info: 'CollisionTail.chamberVandermonde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberVandermonde

/-- info: 'CollisionTail.chamberVandermonde_polynomial_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberVandermonde_polynomial_test

/-- info: 'CollisionTail.chamberVandermonde_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberVandermonde_eq

/-- info: 'CollisionTail.chamberVandermonde_gaussianTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberVandermonde_gaussianTest

/-- info: 'CollisionTail.realChamber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.realChamber

/-- info: 'CollisionTail.realChamber_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.realChamber_measurable

/-- info: 'CollisionTail.gaussianChamberExpectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianChamberExpectation

/-- info: 'CollisionTail.gaussianExpectation_chamber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianExpectation_chamber

/-- info: 'CollisionTail.Spatial.gaussian_vandermonde_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.gaussian_vandermonde_limit

/-- info: 'CollisionTail.Discrete.gaussian_vandermonde_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.gaussian_vandermonde_limit

/-- info: 'CollisionTail.gaussianCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCoefficient

/-- info: 'CollisionTail.gaussianCoefficient_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCoefficient_zero

/-- info: 'CollisionTail.gaussianCoefficient_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCoefficient_even

/-- info: 'CollisionTail.gaussianCoefficient_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCoefficient_odd

/-- info: 'CollisionTail.ScaleData.sqrt_gamma_le_psi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.sqrt_gamma_le_psi

/-- info: 'CollisionTail.DecouplingModel.scaledEta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.scaledEta

/-- info: 'CollisionTail.scale_inverse_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.scale_inverse_power

/-- info: 'CollisionTail.DecouplingModel.scaledEta_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.scaledEta_error

/-- info: 'CollisionTail.ScaleData.psiG_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.psiG_le_one

/-- info: 'CollisionTail.DecouplingModel.scaledEta_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.scaledEta_uniform

/-- info: 'CollisionTail.determinant_row_column_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.determinant_row_column_factors

/-- info: 'CollisionTail.leading_derivative_determinant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.leading_derivative_determinant

/-- info: 'CollisionTail.leading_power_determinant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.leading_power_determinant

/-- info: 'CollisionTail.leading_expansionTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.leading_expansionTerm

/-- info: 'CollisionTail.derivativeDet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.derivativeDet

/-- info: 'CollisionTail.normalizedTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.normalizedTerm

/-- info: 'CollisionTail.normalizedTerm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.normalizedTerm_eq

/-- info: 'CollisionTail.derivativeDet_zero_of_repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.derivativeDet_zero_of_repeated

/-- info: 'CollisionTail.constant_power_det_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.constant_power_det_zero

/-- info: 'CollisionTail.minimum_degree_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.minimum_degree_classification

/-- info: 'CollisionTail.minimalTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.minimalTerm

/-- info: 'CollisionTail.minimalTerm_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.minimalTerm_leading

/-- info: 'CollisionTail.minimalTerm_zero_unless_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.minimalTerm_zero_unless_leading

/-- info: 'CollisionTail.minimal_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.minimal_sum

/-- info: 'CollisionTail.power_gap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.power_gap_bound

/-- info: 'CollisionTail.normalizedTerm_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.normalizedTerm_error

/-- info: 'CollisionTail.finite_normalized_expansion_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.finite_normalized_expansion_error

/-- info: 'CollisionTail.DecouplingModel.localEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.localEntry

/-- info: 'CollisionTail.DecouplingModel.local_determinant_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.local_determinant_limit

/-- info: 'CollisionTail.rho_derivative_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.rho_derivative_continuous

/-- info: 'CollisionTail.local_polynomial_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.local_polynomial_bound

/-- info: 'CollisionTail.DecouplingModel.localEntry_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.localEntry_uniform

/-- info: 'CollisionTail.DecouplingModel.kernelRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.kernelRatio

/-- info: 'CollisionTail.DecouplingModel.contourError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.contourError

/-- info: 'CollisionTail.DecouplingModel.localEntry_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.localEntry_error

/-- info: 'CollisionTail.DecouplingModel.kernel_determinant_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.kernel_determinant_error

/-- info: 'CollisionTail.ScaleData.exp_le_psi_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.exp_le_psi_power

/-- info: 'CollisionTail.DecouplingModel.kernel_determinant_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.kernel_determinant_limit

/-- info: 'WeightedPaths.term_le_unrestricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.term_le_unrestricted

/-- info: 'WeightedPaths.eventLaw_le_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.eventLaw_le_endpoint

/-- info: 'WeightedPaths.term_zero_of_endpoint_not_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.term_zero_of_endpoint_not_initial

/-- info: 'Mixed.boundedIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.boundedIndependent

/-- info: 'Mixed.boundedIndependent_eq_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.boundedIndependent_eq_product

/-- info: 'Mixed.killed_le_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.killed_le_product

/-- info: 'Mixed.killed_zero_outside_chamber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mixed.killed_zero_outside_chamber

/-- info: 'PureBirth.killed_le_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PureBirth.killed_le_product

/-- info: 'PureBirth.killed_zero_outside_chamber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PureBirth.killed_zero_outside_chamber

/-- info: 'CollisionTail.Spatial.karlinMcGregorModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.karlinMcGregorModel

/-- info: 'CollisionTail.Discrete.karlinMcGregorModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.karlinMcGregorModel

/-- info: 'CollisionTail.one_add_norm_pow_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.one_add_norm_pow_bound

/-- info: 'CollisionTail.GaussianModel.window_polynomial_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.window_polynomial_moment

/-- info: 'CollisionTail.KarlinMcGregorModel.product_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.product_atom

/-- info: 'CollisionTail.KarlinMcGregorModel.killedDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedDensity

/-- info: 'CollisionTail.KarlinMcGregorModel.killedDensity_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedDensity_bounds

/-- info: 'CollisionTail.KarlinMcGregorModel.killedDensity_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedDensity_mass

/-- info: 'CollisionTail.KarlinMcGregorModel.killedObservable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedObservable

/-- info: 'CollisionTail.KarlinMcGregorModel.killedObservable_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedObservable_bound

/-- info: 'CollisionTail.KarlinMcGregorModel.killedObservable_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedObservable_integrable

/-- info: 'CollisionTail.KarlinMcGregorModel.killedExpectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedExpectation

/-- info: 'CollisionTail.KarlinMcGregorModel.killedExpectation_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedExpectation_eq_sum

/-- info: 'CollisionTail.vandermonde_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.vandermonde_ofReal

/-- info: 'CollisionTail.KarlinMcGregorModel.orderedRatioObservable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.orderedRatioObservable

/-- info: 'CollisionTail.KarlinMcGregorModel.leadingObservable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.leadingObservable

/-- info: 'CollisionTail.KarlinMcGregorModel.leadingScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.leadingScale

/-- info: 'CollisionTail.KarlinMcGregorModel.window_pointwise_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.window_pointwise_comparison

/-- info: 'CollisionTail.KarlinMcGregorModel.base_probability_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.base_probability_positive

/-- info: 'CollisionTail.KarlinMcGregorModel.orderedRatio_atom_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.orderedRatio_atom_identity

/-- info: 'CollisionTail.KarlinMcGregorModel.window_change_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.window_change_initial

/-- info: 'CollisionTail.KarlinMcGregorModel.gaussian_leading_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.gaussian_leading_limit

/-- info: 'CollisionTail.KarlinMcGregorModel.window_expectation_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.window_expectation_comparison

/-- info: 'CollisionTail.GaussianModel.productWindow_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.productWindow_exponential

/-- info: 'CollisionTail.KarlinMcGregorModel.killed_complement_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killed_complement_bound

/-- info: 'CollisionTail.collisionDegree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.collisionDegree_eq

/-- info: 'CollisionTail.collisionDegree_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.collisionDegree_twice

/-- info: 'CollisionTail.KarlinMcGregorModel.killed_expectation_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killed_expectation_comparison

/-- info: 'CollisionTail.KarlinMcGregorModel.leadingScale_eq_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.leadingScale_eq_rpow

/-- info: 'CollisionTail.KarlinMcGregorModel.proposition_3_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.proposition_3_10

/-- info: 'CollisionTail.Spatial.proposition_3_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_3_10

/-- info: 'CollisionTail.Discrete.proposition_3_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_3_10

/-- info: 'LogPhase.argument_slitPlane_nonreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LogPhase.argument_slitPlane_nonreal

/-- info: 'LogPhase.atom_hasDerivAt_nonreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LogPhase.atom_hasDerivAt_nonreal

/-- info: 'LogPhase.phase_hasDerivAt_nonreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LogPhase.phase_hasDerivAt_nonreal

/-- info: 'LogPhase.jet_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LogPhase.jet_conjugate

/-- info: 'Stationary.selectedZero_real_of_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stationary.selectedZero_real_of_conjugate

/-- info: 'Stationary.selectedPhaseZero_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stationary.selectedPhaseZero_real

/-- info: 'CollisionTail.Spatial.stationaryPoint_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.stationaryPoint_real

/-- info: 'CollisionTail.Discrete.stationaryPoint_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.stationaryPoint_real

/-- info: 'CollisionTail.stationaryVector_complex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.stationaryVector_complex_eq

/-- info: 'CollisionTail.Spatial.stationaryVector_complex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.stationaryVector_complex_eq

/-- info: 'CollisionTail.Discrete.stationaryVector_complex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.stationaryVector_complex_eq

/-- info: 'Stationary.selectedZero_eq_of_local_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stationary.selectedZero_eq_of_local_zero_iff

/-- info: 'LogPhase.stationaryEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LogPhase.stationaryEquation

/-- info: 'LogPhase.stationaryEquation_zero_iff_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LogPhase.stationaryEquation_zero_iff_small

/-- info: 'LogPhase.stationaryEquation_selected_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LogPhase.stationaryEquation_selected_real

/-- info: 'CollisionTail.Spatial.paperStationaryPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.paperStationaryPoint

/-- info: 'CollisionTail.Discrete.paperStationaryPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.paperStationaryPoint

/-- info: 'CollisionTail.Spatial.paperStationaryPoint_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.paperStationaryPoint_real

/-- info: 'CollisionTail.Discrete.paperStationaryPoint_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.paperStationaryPoint_real

/-- info: 'CollisionTail.Spatial.paperStationaryPoint_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.paperStationaryPoint_agrees

/-- info: 'CollisionTail.Discrete.paperStationaryPoint_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.paperStationaryPoint_agrees

/-- info: 'CollisionTail.Spatial.paperStationaryVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.paperStationaryVector

/-- info: 'CollisionTail.Discrete.paperStationaryVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.paperStationaryVector

/-- info: 'CollisionTail.Spatial.paperStationaryVector_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.paperStationaryVector_agrees

/-- info: 'CollisionTail.Discrete.paperStationaryVector_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.paperStationaryVector_agrees

/-- info: 'CollisionTail.Spatial.paperStationaryVector_complex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.paperStationaryVector_complex_eq

/-- info: 'CollisionTail.Discrete.paperStationaryVector_complex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.paperStationaryVector_complex_eq

/-- info: 'CollisionTail.KarlinMcGregorModel.killedObservableWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedObservableWith

/-- info: 'CollisionTail.KarlinMcGregorModel.killedExpectationWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedExpectationWith

/-- info: 'CollisionTail.KarlinMcGregorModel.killedObservableWith_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedObservableWith_bound

/-- info: 'CollisionTail.KarlinMcGregorModel.killedObservableWith_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedObservableWith_integrable

/-- info: 'CollisionTail.KarlinMcGregorModel.killedExpectationWith_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedExpectationWith_eq_sum

/-- info: 'CollisionTail.KarlinMcGregorModel.killed_extension_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killed_extension_error

/-- info: 'CollisionTail.KarlinMcGregorModel.proposition_3_10_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.proposition_3_10_with

/-- info: 'CollisionTail.gaussianChamberExpectationReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianChamberExpectationReal

/-- info: 'CollisionTail.gaussianChamberExpectation_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianChamberExpectation_ofReal

/-- info: 'CollisionTail.KarlinMcGregorModel.killedExpectationReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedExpectationReal

/-- info: 'CollisionTail.KarlinMcGregorModel.killedExpectationWith_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedExpectationWith_ofReal

/-- info: 'CollisionTail.KarlinMcGregorModel.killedExpectationReal_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedExpectationReal_eq_sum

/-- info: 'CollisionTail.KarlinMcGregorModel.proposition_3_10_real_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.proposition_3_10_real_with

/-- info: 'CollisionTail.Spatial.proposition_3_10_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_3_10_paper

/-- info: 'CollisionTail.Discrete.proposition_3_10_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_3_10_paper

/-- info: 'CollisionTail.collisionConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.collisionConstant

/-- info: 'CollisionTail.collisionConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.collisionConstant_pos

/-- info: 'CollisionTail.collisionConstant_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.collisionConstant_zero

/-- info: 'CollisionTail.collisionConstant_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.collisionConstant_one

/-- info: 'CollisionTail.collisionConstant_succ_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.collisionConstant_succ_raw

/-- info: 'CollisionTail.gamma_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gamma_three_halves

/-- info: 'CollisionTail.collisionConstant_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.collisionConstant_succ

/-- info: 'CollisionTail.collisionConstant_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.collisionConstant_add_two

/-- info: 'CollisionTail.collisionConstant_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.collisionConstant_two

/-- info: 'CollisionTail.collisionConstant_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.collisionConstant_three

/-- info: 'CollisionTail.collisionConstant_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.collisionConstant_unique

/-- info: 'CollisionTail.gaussianCollisionConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCollisionConstant

/-- info: 'CollisionTail.chamberVandermondeReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberVandermondeReal

/-- info: 'CollisionTail.chamberVandermondeReal_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberVandermondeReal_ofReal

/-- info: 'CollisionTail.chamberVandermondeReal_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberVandermondeReal_continuous

/-- info: 'CollisionTail.chamberVandermondeReal_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberVandermondeReal_nonneg

/-- info: 'CollisionTail.chamberVandermondeReal_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberVandermondeReal_pos

/-- info: 'CollisionTail.chamberVandermondeReal_gaussian_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberVandermondeReal_gaussian_integrable

/-- info: 'CollisionTail.gaussianCollisionConstant_eq_expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCollisionConstant_eq_expectation

/-- info: 'CollisionTail.chamberVandermondeReal_density_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberVandermondeReal_density_integrable

/-- info: 'CollisionTail.gaussianCollisionConstant_eq_density_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCollisionConstant_eq_density_integral

/-- info: 'CollisionTail.gaussianCollisionConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCollisionConstant_pos

/-- info: 'CollisionTail.gaussianCollisionConstant_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCollisionConstant_zero

/-- info: 'CollisionTail.gaussianCollisionConstant_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCollisionConstant_one

/-- info: 'CollisionTail.gaussianCollisionConstant_eq_iff_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCollisionConstant_eq_iff_add_two

/-- info: 'CollisionTail.gaussianReal_two_positive_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianReal_two_positive_part

/-- info: 'CollisionTail.gaussianGapVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianGapVector

/-- info: 'CollisionTail.gaussianGapVector_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianGapVector_norm_sq

/-- info: 'CollisionTail.gaussianGapVector_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianGapVector_inner

/-- info: 'CollisionTail.gaussianGapVector_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianGapVector_map

/-- info: 'CollisionTail.chamberVandermondeReal_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberVandermondeReal_two

/-- info: 'CollisionTail.gaussianCollisionConstant_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCollisionConstant_two

/-- info: 'CollisionTail.gaussianCollisionConstant_eq_collisionConstant_of_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCollisionConstant_eq_collisionConstant_of_le_two

/-- info: 'CollisionTail.Spatial.karlinMcGregorModel_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.karlinMcGregorModel_scales

/-- info: 'CollisionTail.Discrete.karlinMcGregorModel_scales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.karlinMcGregorModel_scales

/-- info: 'CollisionTail.Spatial.scales_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.scales_rate

/-- info: 'CollisionTail.Discrete.scales_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.scales_rate

/-- info: 'CollisionTail.KarlinMcGregorModel.killedMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedMass

/-- info: 'CollisionTail.KarlinMcGregorModel.killedExpectationReal_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedExpectationReal_one

/-- info: 'CollisionTail.KarlinMcGregorModel.killedMass_normalized_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedMass_normalized_error

/-- info: 'CollisionTail.KarlinMcGregorModel.collision_tail_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.collision_tail_integral

/-- info: 'CollisionTail.KarlinMcGregorModel.killedMass_normalized_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedMass_normalized_tendsto

/-- info: 'CollisionTail.KarlinMcGregorModel.killedMass_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedMass_two_sided

/-- info: 'CollisionTail.KarlinMcGregorModel.killedMass_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedMass_tendsto_zero

/-- info: 'CollisionTail.Spatial.killedMass_eq_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.killedMass_eq_survival

/-- info: 'CollisionTail.Discrete.killedMass_eq_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.killedMass_eq_survival

/-- info: 'CollisionTail.Spatial.collision_tail_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.collision_tail_integral

/-- info: 'CollisionTail.Discrete.collision_tail_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.collision_tail_integral

/-- info: 'CollisionTail.Spatial.normalized_survival_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.normalized_survival_tendsto

/-- info: 'CollisionTail.Discrete.normalized_survival_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.normalized_survival_tendsto

/-- info: 'CollisionTail.Spatial.survival_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.survival_two_sided

/-- info: 'CollisionTail.Discrete.survival_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.survival_two_sided

/-- info: 'CollisionTail.Spatial.survival_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.survival_tendsto_zero

/-- info: 'CollisionTail.Discrete.survival_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.survival_tendsto_zero

/-- info: 'CollisionTail.Spatial.theorem_1_13_of_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.theorem_1_13_of_le_two

/-- info: 'CollisionTail.Discrete.theorem_1_13_of_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.theorem_1_13_of_le_two

/-- info: 'GaussianVandermonde.Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.Space

/-- info: 'GaussianVandermonde.GrassmannMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.GrassmannMatrix

/-- info: 'GaussianVandermonde.exteriorBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.exteriorBasis

/-- info: 'GaussianVandermonde.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.regular

/-- info: 'GaussianVandermonde.creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.creation

/-- info: 'GaussianVandermonde.creation_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.creation_square

/-- info: 'GaussianVandermonde.creation_anticommute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.creation_anticommute

/-- info: 'GaussianVandermonde.creation_product_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.creation_product_commutes

/-- info: 'GaussianVandermonde.basisVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.basisVector





/-- info: 'GaussianVandermonde.leftPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.leftPrimitive

/-- info: 'GaussianVandermonde.leftPrimitive_eq_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.leftPrimitive_eq_interval

/-- info: 'GaussianVandermonde.hasDerivAt_leftPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.hasDerivAt_leftPrimitive

/-- info: 'GaussianVandermonde.continuous_leftPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.continuous_leftPrimitive

/-- info: 'GaussianVandermonde.norm_leftPrimitive_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.norm_leftPrimitive_le

/-- info: 'GaussianVandermonde.leftPrimitive_tendsto_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.leftPrimitive_tendsto_bot

/-- info: 'GaussianVandermonde.leftPrimitive_tendsto_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.leftPrimitive_tendsto_top

/-- info: 'GaussianVandermonde.creationCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.creationCLM

/-- info: 'GaussianVandermonde.curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.curve

/-- info: 'GaussianVandermonde.primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.primitive

/-- info: 'GaussianVandermonde.area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.area

/-- info: 'GaussianVandermonde.curve_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.curve_integrable

/-- info: 'GaussianVandermonde.curve_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.curve_continuous

/-- info: 'GaussianVandermonde.primitive_eq_creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.primitive_eq_creation


/-- info: 'GaussianVandermonde.primitive_curve_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.primitive_curve_integrable

/-- info: 'GaussianVandermonde.primitive_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.primitive_hasDerivAt

/-- info: 'GaussianVandermonde.area_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.area_hasDerivAt

/-- info: 'GaussianVandermonde.area_commutes_creation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.area_commutes_creation

/-- info: 'GaussianVandermonde.area_commutes_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.area_commutes_primitive

/-- info: 'GaussianVandermonde.area_commutes_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.area_commutes_curve

/-- info: 'GaussianVandermonde.primitive_curve_primitive_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.primitive_curve_primitive_zero

/-- info: 'GaussianVandermonde.hasDerivAt_pow_of_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.hasDerivAt_pow_of_commute

/-- info: 'GaussianVandermonde.evenPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenPrimitive

/-- info: 'GaussianVandermonde.oddPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddPrimitive

/-- info: 'GaussianVandermonde.evenPrimitive_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenPrimitive_zero

/-- info: 'GaussianVandermonde.evenPrimitive_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenPrimitive_hasDerivAt

/-- info: 'GaussianVandermonde.oddPrimitive_mul_curve_mul_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddPrimitive_mul_curve_mul_primitive

/-- info: 'GaussianVandermonde.oddPrimitive_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddPrimitive_hasDerivAt

/-- info: 'GaussianVandermonde.evenPrimitive_tendsto_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenPrimitive_tendsto_bot

/-- info: 'GaussianVandermonde.oddPrimitive_tendsto_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddPrimitive_tendsto_bot

/-- info: 'GaussianVandermonde.volumeSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.volumeSlice

/-- info: 'GaussianVandermonde.volumeSlice_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.volumeSlice_self

/-- info: 'GaussianVandermonde.volumeLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.volumeLift

/-- info: 'GaussianVandermonde.volumeLift_iotaMulti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.volumeLift_iotaMulti

/-- info: 'GaussianVandermonde.exteriorBasis_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.exteriorBasis_empty

/-- info: 'GaussianVandermonde.volumeLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.volumeLinear

/-- info: 'GaussianVandermonde.volumeCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.volumeCLM

/-- info: 'GaussianVandermonde.volumeCLM_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.volumeCLM_regular

/-- info: 'GaussianVandermonde.creation_product_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.creation_product_regular

/-- info: 'GaussianVandermonde.volumeCLM_creation_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.volumeCLM_creation_product

/-- info: 'GaussianVandermonde.norm_evenPrimitive_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.norm_evenPrimitive_le

/-- info: 'GaussianVandermonde.evenPrimitive_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenPrimitive_continuous

/-- info: 'GaussianVandermonde.oddPrimitive_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddPrimitive_continuous

/-- info: 'GaussianVandermonde.integrable_mul_of_bounded_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.integrable_mul_of_bounded_left

/-- info: 'GaussianVandermonde.evenPrimitive_curve_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenPrimitive_curve_integrable

/-- info: 'GaussianVandermonde.oddPrimitive_curve_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddPrimitive_curve_integrable

/-- info: 'GaussianVandermonde.leftPrimitive_even_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.leftPrimitive_even_curve

/-- info: 'GaussianVandermonde.leftPrimitive_odd_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.leftPrimitive_odd_curve

/-- info: 'GaussianVandermonde.orderedPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.orderedPrimitive

/-- info: 'GaussianVandermonde.orderedPrimitive_even_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.orderedPrimitive_even_odd



/-- info: 'GaussianVandermonde.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.word

/-- info: 'GaussianVandermonde.word_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.word_snoc

/-- info: 'GaussianVandermonde.word_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.word_continuous

/-- info: 'GaussianVandermonde.norm_word_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.norm_word_le

/-- info: 'GaussianVandermonde.word_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.word_integrable

/-- info: 'GaussianVandermonde.orderedBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.orderedBelow

/-- info: 'GaussianVandermonde.orderedBelow_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.orderedBelow_measurable

/-- info: 'GaussianVandermonde.orderedBelow_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.orderedBelow_snoc

/-- info: 'GaussianVandermonde.orderedIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.orderedIntegral

/-- info: 'GaussianVandermonde.orderedIntegral_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.orderedIntegral_zero

/-- info: 'GaussianVandermonde.orderedIntegral_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.orderedIntegral_succ

/-- info: 'GaussianVandermonde.orderedIntegral_eq_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.orderedIntegral_eq_primitive

/-- info: 'GaussianVandermonde.upperBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.upperBox

/-- info: 'GaussianVandermonde.upperBox_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.upperBox_measurable

/-- info: 'GaussianVandermonde.upperBox_aecover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.upperBox_aecover

/-- info: 'GaussianVandermonde.orderedIntegral_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.orderedIntegral_tendsto

/-- info: 'GaussianVandermonde.matrix_chamber_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.matrix_chamber_even

/-- info: 'GaussianVandermonde.matrix_chamber_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.matrix_chamber_odd

/-- info: 'GaussianVandermonde.determinant_chamber_eq_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.determinant_chamber_eq_volume

/-- info: 'GaussianVandermonde.deBruijn_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.deBruijn_even

/-- info: 'GaussianVandermonde.deBruijn_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.deBruijn_odd

/-- info: 'GaussianVandermonde.gamma_add_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gamma_add_nat

/-- info: 'GaussianVandermonde.det_vandermonde_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.det_vandermonde_nat

/-- info: 'GaussianVandermonde.gamma_hankel_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gamma_hankel_det

/-- info: 'GaussianVandermonde.gaussianPairMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianPairMatrix

/-- info: 'GaussianVandermonde.gaussianPairMatrix_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianPairMatrix_det

/-- info: 'GaussianVandermonde.evenWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenWeight

/-- info: 'GaussianVandermonde.oddWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddWeight

/-- info: 'GaussianVandermonde.evenWeight_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenWeight_continuous

/-- info: 'GaussianVandermonde.oddWeight_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddWeight_continuous

/-- info: 'GaussianVandermonde.gaussian_monomial_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussian_monomial_integrable

/-- info: 'GaussianVandermonde.evenWeight_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenWeight_integrable

/-- info: 'GaussianVandermonde.oddWeight_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddWeight_integrable

/-- info: 'GaussianVandermonde.evenWeight_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenWeight_neg

/-- info: 'GaussianVandermonde.oddWeight_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddWeight_neg

/-- info: 'GaussianVandermonde.evenWeight_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenWeight_hasDerivAt

/-- info: 'GaussianVandermonde.evenWeight_tendsto_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenWeight_tendsto_top

/-- info: 'GaussianVandermonde.evenWeight_tendsto_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenWeight_tendsto_bot

/-- info: 'GaussianVandermonde.leftPrimitive_oddWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.leftPrimitive_oddWeight

/-- info: 'GaussianVandermonde.integral_oddWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.integral_oddWeight

/-- info: 'GaussianVandermonde.evenWeight_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenWeight_mul


/-- info: 'GaussianVandermonde.integral_evenWeight_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.integral_evenWeight_mul

/-- info: 'GaussianVandermonde.integral_evenWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.integral_evenWeight

/-- info: 'GaussianVandermonde.scalarPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.scalarPair

/-- info: 'GaussianVandermonde.primitive_product_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.primitive_product_integrable

/-- info: 'GaussianVandermonde.scalarPair_add_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.scalarPair_add_swap

/-- info: 'GaussianVandermonde.leftPrimitive_even_reflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.leftPrimitive_even_reflection

/-- info: 'GaussianVandermonde.scalarPair_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.scalarPair_of_even

/-- info: 'GaussianVandermonde.integral_zero_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.integral_zero_of_odd

/-- info: 'GaussianVandermonde.scalarPair_even_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.scalarPair_even_even

/-- info: 'GaussianVandermonde.scalarPair_odd_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.scalarPair_odd_even

/-- info: 'GaussianVandermonde.scalarPair_even_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.scalarPair_even_odd

/-- info: 'GaussianVandermonde.scalarPair_odd_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.scalarPair_odd_odd

/-- info: 'GaussianVandermonde.weightedCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.weightedCurve

/-- info: 'GaussianVandermonde.weightedCurve_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.weightedCurve_integrable

/-- info: 'GaussianVandermonde.weightedCurve_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.weightedCurve_continuous

/-- info: 'GaussianVandermonde.curve_weightedCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.curve_weightedCurve

/-- info: 'GaussianVandermonde.primitive_weightedCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.primitive_weightedCurve

/-- info: 'GaussianVandermonde.total_curve_weightedCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.total_curve_weightedCurve

/-- info: 'GaussianVandermonde.total_area_weightedCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.total_area_weightedCurve

/-- info: 'GaussianVandermonde.sum_creation_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.sum_creation_product

/-- info: 'GaussianVandermonde.gaussianWeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianWeights

/-- info: 'GaussianVandermonde.gaussianWeights_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianWeights_integrable

/-- info: 'GaussianVandermonde.gaussianWeights_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianWeights_continuous

/-- info: 'GaussianVandermonde.gaussianCombination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianCombination

/-- info: 'GaussianVandermonde.gaussianCombination_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianCombination_integrable

/-- info: 'GaussianVandermonde.gaussianCombination_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianCombination_continuous

/-- info: 'GaussianVandermonde.gaussianCombination_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianCombination_total

/-- info: 'GaussianVandermonde.gaussian_even_even_area_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussian_even_even_area_zero

/-- info: 'GaussianVandermonde.gaussian_odd_even_area_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussian_odd_even_area_swap

/-- info: 'GaussianVandermonde.gaussianCombination_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianCombination_area

/-- info: 'GaussianVandermonde.parityEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.parityEquiv

/-- info: 'GaussianVandermonde.evenDirection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenDirection

/-- info: 'GaussianVandermonde.oddDirection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddDirection

/-- info: 'GaussianVandermonde.gaussianVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianVector



/-- info: 'GaussianVandermonde.evenDirection_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenDirection_left

/-- info: 'GaussianVandermonde.evenDirection_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenDirection_right

/-- info: 'GaussianVandermonde.oddDirection_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddDirection_left

/-- info: 'GaussianVandermonde.oddDirection_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddDirection_right

/-- info: 'GaussianVandermonde.gaussianVector_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianVector_left

/-- info: 'GaussianVandermonde.gaussianVector_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianVector_right

/-- info: 'GaussianVandermonde.gaussianPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianPolynomial

/-- info: 'GaussianVandermonde.gaussianPolynomial_monic_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianPolynomial_monic_degree

/-- info: 'GaussianVandermonde.gaussianVector_eq_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianVector_eq_polynomial

/-- info: 'GaussianVandermonde.gaussianVector_determinant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianVector_determinant

/-- info: 'GaussianVandermonde.square_zero_add_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.square_zero_add_pow

/-- info: 'GaussianVandermonde.nilpotent_sum_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.nilpotent_sum_powers

/-- info: 'GaussianVandermonde.creation_pair_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.creation_pair_square

/-- info: 'GaussianVandermonde.creation_pairs_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.creation_pairs_commute

/-- info: 'GaussianVandermonde.creation_pair_divided_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.creation_pair_divided_power

/-- info: 'GaussianVandermonde.interleave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.interleave

/-- info: 'GaussianVandermonde.interleave_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.interleave_even

/-- info: 'GaussianVandermonde.interleave_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.interleave_odd

/-- info: 'GaussianVandermonde.creation_interleave_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.creation_interleave_product

/-- info: 'GaussianVandermonde.paired_creation_det_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.paired_creation_det_even

/-- info: 'GaussianVandermonde.paired_creation_det_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.paired_creation_det_odd

/-- info: 'GaussianVandermonde.differenceMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.differenceMatrix

/-- info: 'GaussianVandermonde.differenceMatrix_mul_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.differenceMatrix_mul_zero

/-- info: 'GaussianVandermonde.differenceMatrix_mul_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.differenceMatrix_mul_succ

/-- info: 'GaussianVandermonde.differenceMatrix_diag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.differenceMatrix_diag

/-- info: 'GaussianVandermonde.differenceMatrix_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.differenceMatrix_det

/-- info: 'GaussianVandermonde.augmentedPochhammer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.augmentedPochhammer

/-- info: 'GaussianVandermonde.augmentedPochhammer_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.augmentedPochhammer_cast

/-- info: 'GaussianVandermonde.augmentedPochhammer_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.augmentedPochhammer_last

/-- info: 'GaussianVandermonde.augmentedPochhammer_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.augmentedPochhammer_zero

/-- info: 'GaussianVandermonde.pochhammer_eval_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.pochhammer_eval_difference

/-- info: 'GaussianVandermonde.augmentedPochhammer_det_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.augmentedPochhammer_det_succ

/-- info: 'GaussianVandermonde.augmentedPochhammer_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.augmentedPochhammer_det

/-- info: 'GaussianVandermonde.evenOrderEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenOrderEquiv

/-- info: 'GaussianVandermonde.oddOrderEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddOrderEquiv

/-- info: 'GaussianVandermonde.evenOrderEquiv_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenOrderEquiv_left

/-- info: 'GaussianVandermonde.evenOrderEquiv_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.evenOrderEquiv_right

/-- info: 'GaussianVandermonde.oddOrderEquiv_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddOrderEquiv_left

/-- info: 'GaussianVandermonde.oddOrderEquiv_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.oddOrderEquiv_right

/-- info: 'GaussianVandermonde.leftBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.leftBasis

/-- info: 'GaussianVandermonde.rightBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.rightBasis

/-- info: 'GaussianVandermonde.leftBasis_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.leftBasis_left

/-- info: 'GaussianVandermonde.leftBasis_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.leftBasis_right

/-- info: 'GaussianVandermonde.rightBasis_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.rightBasis_left

/-- info: 'GaussianVandermonde.rightBasis_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.rightBasis_right

/-- info: 'GaussianVandermonde.gaussianBasis_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianBasis_left

/-- info: 'GaussianVandermonde.gaussianBasis_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianBasis_right

/-- info: 'GaussianVandermonde.gaussianBasis_eq_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianBasis_eq_vector

/-- info: 'GaussianVandermonde.leftLinearCombination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.leftLinearCombination

/-- info: 'GaussianVandermonde.leftLinearCombination_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.leftLinearCombination_left

/-- info: 'GaussianVandermonde.leftLinearCombination_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.leftLinearCombination_right

/-- info: 'GaussianVandermonde.interleave_block_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.interleave_block_det

/-- info: 'GaussianVandermonde.augmentColumns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.augmentColumns

/-- info: 'GaussianVandermonde.interleave_augmented_block_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.interleave_augmented_block_det

/-- info: 'GaussianVandermonde.gaussianAugmentedMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianAugmentedMatrix

/-- info: 'GaussianVandermonde.gaussianAugmentedMatrix_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianAugmentedMatrix_det

/-- info: 'GaussianVandermonde.gaussianChamberIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianChamberIntegral

/-- info: 'GaussianVandermonde.gaussianChamberIntegral_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianChamberIntegral_even

/-- info: 'GaussianVandermonde.gaussianChamberIntegral_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianChamberIntegral_odd

/-- info: 'GaussianVandermonde.gaussianChamberIntegral_even_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianChamberIntegral_even_value

/-- info: 'GaussianVandermonde.gaussianChamberIntegral_odd_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianChamberIntegral_odd_value

/-- info: 'GaussianVandermonde.gaussianCollisionConstant_eq_chamberIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianCollisionConstant_eq_chamberIntegral

/-- info: 'GaussianVandermonde.gaussianChamberIntegral_even_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianChamberIntegral_even_step

/-- info: 'GaussianVandermonde.gaussianChamberIntegral_odd_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianChamberIntegral_odd_step

/-- info: 'GaussianVandermonde.gamma_half_factor_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gamma_half_factor_even

/-- info: 'GaussianVandermonde.gamma_half_factor_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gamma_half_factor_odd

/-- info: 'GaussianVandermonde.sqrt_pi_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.sqrt_pi_factor

/-- info: 'GaussianVandermonde.gaussianChamberIntegral_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianChamberIntegral_add_two

/-- info: 'GaussianVandermonde.gaussian_prefactor_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussian_prefactor_add_two

/-- info: 'GaussianVandermonde.gaussianCollisionConstant_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GaussianVandermonde.gaussianCollisionConstant_add_two

/-- info: 'CollisionTail.gaussianCollisionConstant_eq_collisionConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianCollisionConstant_eq_collisionConstant

/-- info: 'CollisionTail.gaussian_vandermonde_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussian_vandermonde_integral

/-- info: 'CollisionTail.Spatial.theorem_1_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.theorem_1_13

/-- info: 'CollisionTail.Discrete.theorem_1_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.theorem_1_13

/-- info: 'CollisionTail.Spatial.theorem_1_13_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.theorem_1_13_paper

/-- info: 'CollisionTail.Discrete.theorem_1_13_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.theorem_1_13_paper

/-- info: 'CollisionTail.KarlinMcGregorModel.killedMass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedMass_nonneg

/-- info: 'CollisionTail.KarlinMcGregorModel.killedDensity_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedDensity_integrable

/-- info: 'CollisionTail.KarlinMcGregorModel.killedEndpointMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedEndpointMeasure

/-- info: 'CollisionTail.KarlinMcGregorModel.killedEndpointMeasure_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedEndpointMeasure_univ

/-- info: 'CollisionTail.KarlinMcGregorModel.killedEndpointMeasure_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.killedEndpointMeasure_singleton

/-- info: 'CollisionTail.KarlinMcGregorModel.conditionedEndpointMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.conditionedEndpointMeasure

/-- info: 'CollisionTail.KarlinMcGregorModel.conditionedEndpointMeasure_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.conditionedEndpointMeasure_probability

/-- info: 'CollisionTail.KarlinMcGregorModel.conditionedEndpointMeasure_real_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.conditionedEndpointMeasure_real_singleton

/-- info: 'CollisionTail.KarlinMcGregorModel.conditionedExpectationReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.conditionedExpectationReal

/-- info: 'CollisionTail.KarlinMcGregorModel.conditionedObservable_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.conditionedObservable_integrable

/-- info: 'CollisionTail.KarlinMcGregorModel.conditionedExpectationReal_eq_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.conditionedExpectationReal_eq_ratio

/-- info: 'CollisionTail.KarlinMcGregorModel.conditionedExpectationReal_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.conditionedExpectationReal_eq_sum

/-- info: 'CollisionTail.gaussianChamberExpectationReal_eq_expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.gaussianChamberExpectationReal_eq_expectation

/-- info: 'CollisionTail.goeExpectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.goeExpectation

/-- info: 'CollisionTail.goeDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.goeDensity

/-- info: 'CollisionTail.goeDensity_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.goeDensity_nonneg

/-- info: 'CollisionTail.goeDensity_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.goeDensity_continuous

/-- info: 'CollisionTail.goeDensity_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.goeDensity_integrable

/-- info: 'CollisionTail.goeDensity_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.goeDensity_integral

/-- info: 'CollisionTail.goeMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.goeMeasure

/-- info: 'CollisionTail.goeMeasure_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.goeMeasure_probability

/-- info: 'CollisionTail.goeObservable_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.goeObservable_integrable

/-- info: 'CollisionTail.integral_goeMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.integral_goeMeasure

/-- info: 'CollisionTail.collisionConstant_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.collisionConstant_inv

/-- info: 'CollisionTail.goeExpectation_eq_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.goeExpectation_eq_paper

/-- info: 'CollisionTail.goeExpectation_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.goeExpectation_one

/-- info: 'CollisionTail.conditional_ratio_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.conditional_ratio_error

/-- info: 'CollisionTail.conditional_ratio_error_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.conditional_ratio_error_rate

/-- info: 'CollisionTail.KarlinMcGregorModel.proposition_4_2_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.proposition_4_2_with

/-- info: 'CollisionTail.Spatial.proposition_4_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_4_2

/-- info: 'CollisionTail.Discrete.proposition_4_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_4_2

/-- info: 'CollisionTail.KarlinMcGregorModel.conditionedEndpointMeasure_eq_cond_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.conditionedEndpointMeasure_eq_cond_map

/-- info: 'CollisionTail.KarlinMcGregorModel.conditionedExpectationReal_eq_cond_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.conditionedExpectationReal_eq_cond_integral

/-- info: 'CollisionTail.Spatial.conditionedEndpointMeasure_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.conditionedEndpointMeasure_atom

/-- info: 'CollisionTail.Discrete.conditionedEndpointMeasure_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.conditionedEndpointMeasure_atom

/-- info: 'CollisionTail.Spatial.conditionedEndpointMeasure_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.conditionedEndpointMeasure_probability

/-- info: 'CollisionTail.Discrete.conditionedEndpointMeasure_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.conditionedEndpointMeasure_probability

/-- info: 'CollisionTail.Spatial.proposition_4_2_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_4_2_probability

/-- info: 'CollisionTail.Discrete.proposition_4_2_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_4_2_probability

/-- info: 'CollisionTail.Spatial.proposition_4_2_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.proposition_4_2_paper

/-- info: 'CollisionTail.Discrete.proposition_4_2_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.proposition_4_2_paper

/-- info: 'CollisionTail.GaussianModel.freeExpectation_eq_path_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.freeExpectation_eq_path_integral

/-- info: 'CollisionTail.GaussianModel.free_gaussian_limit_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.free_gaussian_limit_with

/-- info: 'Stationary.uniqueLeastZero_of_local_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stationary.uniqueLeastZero_of_local_zero_iff

/-- info: 'CollisionTail.Spatial.uniquePaperStationaryPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.uniquePaperStationaryPoint

/-- info: 'CollisionTail.Discrete.uniquePaperStationaryPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.uniquePaperStationaryPoint

/-- info: 'CollisionTail.Spatial.uniquePaperStationaryPoint_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.uniquePaperStationaryPoint_eventually

/-- info: 'CollisionTail.Discrete.uniquePaperStationaryPoint_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.uniquePaperStationaryPoint_eventually

/-- info: 'CollisionTail.Spatial.theorem_1_20_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.theorem_1_20_ae

/-- info: 'CollisionTail.Discrete.theorem_1_20_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.theorem_1_20_ae

/-- info: 'CollisionTail.integral_standardGaussianMeasure_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.integral_standardGaussianMeasure_real

/-- info: 'CollisionTail.Spatial.theorem_1_20_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.theorem_1_20_free

/-- info: 'CollisionTail.Spatial.theorem_1_20_free_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.theorem_1_20_free_paper

/-- info: 'CollisionTail.Discrete.theorem_1_20_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.theorem_1_20_free

/-- info: 'CollisionTail.Discrete.theorem_1_20_free_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.theorem_1_20_free_paper

/-- info: 'CollisionTail.Spatial.theorem_1_20_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.theorem_1_20_paper

/-- info: 'CollisionTail.Discrete.theorem_1_20_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.theorem_1_20_paper

/-- info: 'CollisionTail.reciprocalShift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.reciprocalShift

/-- info: 'CollisionTail.reciprocalVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.reciprocalVector

/-- info: 'CollisionTail.reciprocalShift_eq_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.reciprocalShift_eq_slope

/-- info: 'CollisionTail.ScaleData.rounding_mean_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.rounding_mean_bound

/-- info: 'CollisionTail.euclidean_norm_le_sum_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.euclidean_norm_le_sum_abs

/-- info: 'CollisionTail.GaussianModel.reciprocal_error_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.reciprocal_error_pointwise

/-- info: 'CollisionTail.GaussianModel.reciprocal_error_weighted_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.reciprocal_error_weighted_moment

/-- info: 'CollisionTail.KarlinMcGregorModel.orderedRatio_polynomial_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.orderedRatio_polynomial_bound

/-- info: 'CollisionTail.KarlinMcGregorModel.window_change_initial_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.window_change_initial_mul

/-- info: 'CollisionTail.KarlinMcGregorModel.reciprocal_killed_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.reciprocal_killed_error

/-- info: 'CollisionTail.GaussianModel.reciprocal_free_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.GaussianModel.reciprocal_free_limit

/-- info: 'CollisionTail.KarlinMcGregorModel.reciprocal_killed_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.reciprocal_killed_limit

/-- info: 'CollisionTail.KarlinMcGregorModel.reciprocal_conditioned_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.KarlinMcGregorModel.reciprocal_conditioned_limit

/-- info: 'CollisionTail.Spatial.reciprocalVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.reciprocalVector

/-- info: 'CollisionTail.Spatial.reciprocalVector_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.reciprocalVector_apply

/-- info: 'CollisionTail.Spatial.corollary_1_21_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.corollary_1_21_free

/-- info: 'CollisionTail.Spatial.corollary_1_21_conditioned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.corollary_1_21_conditioned

/-- info: 'CollisionTail.Spatial.corollary_1_21_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.corollary_1_21_paper

/-- info: 'CollisionTail.Discrete.reciprocalVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.reciprocalVector

/-- info: 'CollisionTail.Discrete.reciprocalVector_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.reciprocalVector_apply

/-- info: 'CollisionTail.Discrete.corollary_1_21_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.corollary_1_21_free

/-- info: 'CollisionTail.Discrete.corollary_1_21_conditioned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.corollary_1_21_conditioned

/-- info: 'CollisionTail.Discrete.corollary_1_21_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.corollary_1_21_paper

/-- info: 'CollisionTail.Discrete.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.shift

/-- info: 'CollisionTail.ScaleData.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.reindex

/-- info: 'CollisionTail.Spatial.shiftedScales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.shiftedScales

/-- info: 'CollisionTail.Discrete.shiftedScales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.shiftedScales

/-- info: 'CollisionTail.nat_sub_image_Ici' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.nat_sub_image_Ici

/-- info: 'CollisionTail.nnreal_sub_image_Ici' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.nnreal_sub_image_Ici

/-- info: 'CollisionTail.ScaleData.gamma_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.gamma_reindex

/-- info: 'CollisionTail.Discrete.shift_meanSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.shift_meanSum

/-- info: 'CollisionTail.Discrete.shift_correctionSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.shift_correctionSum

/-- info: 'CollisionTail.Discrete.shifted_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.shifted_mean

/-- info: 'CollisionTail.Discrete.shifted_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.shifted_correction

/-- info: 'CollisionTail.Spatial.shifted_mean_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.shifted_mean_tendsto

/-- info: 'CollisionTail.Discrete.shifted_mean_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.shifted_mean_tendsto

/-- info: 'CollisionTail.Spatial.shifted_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.shifted_gamma

/-- info: 'CollisionTail.Discrete.shifted_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.shifted_gamma

/-- info: 'CollisionTail.ScaleData.centre_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.centre_difference

/-- info: 'CollisionTail.ScaleData.variance_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.variance_difference

/-- info: 'CollisionTail.nonneg_ratio_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.nonneg_ratio_error

/-- info: 'CollisionTail.ratio_tendsto_one_of_squared_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ratio_tendsto_one_of_squared_error

/-- info: 'CollisionTail.Bounds.shiftMeanBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Bounds.shiftMeanBound

/-- info: 'CollisionTail.Bounds.shiftCorrectionBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Bounds.shiftCorrectionBound

/-- info: 'CollisionTail.shiftScaleConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.shiftScaleConstant

/-- info: 'CollisionTail.Bounds.shiftMeanBound_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Bounds.shiftMeanBound_pos

/-- info: 'CollisionTail.shiftScaleConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.shiftScaleConstant_pos

/-- info: 'CollisionTail.Discrete.meanSum_shiftBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.meanSum_shiftBound

/-- info: 'CollisionTail.Discrete.correctionSum_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.correctionSum_abs

/-- info: 'CollisionTail.ScaleData.shift_variance_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.shift_variance_bound

/-- info: 'CollisionTail.Spatial.shifted_variance_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.shifted_variance_bound

/-- info: 'CollisionTail.Discrete.shifted_variance_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.shifted_variance_bound

/-- info: 'CollisionTail.ShiftedScaleComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ShiftedScaleComparison

/-- info: 'CollisionTail.ScaleData.shifted_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.ScaleData.shifted_comparison

/-- info: 'CollisionTail.Spatial.lemma_4_1_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.lemma_4_1_paper

/-- info: 'CollisionTail.Discrete.lemma_4_1_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.lemma_4_1_paper

/-- info: 'WeightedPaths.weight_time_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.weight_time_shift

/-- info: 'WeightedPaths.survives_time_shift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.survives_time_shift

/-- info: 'CollisionTail.Discrete.shift_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.shift_step

/-- info: 'CollisionTail.Discrete.shift_killed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.shift_killed

/-- info: 'CollisionTail.Discrete.shift_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.shift_survival

/-- info: 'CollisionTail.nat_sub_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.nat_sub_tendsto_atTop

/-- info: 'CollisionTail.nnreal_sub_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.nnreal_sub_tendsto_atTop

/-- info: 'CollisionTail.survival_ratio_of_normalized_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.survival_ratio_of_normalized_limits

/-- info: 'CollisionTail.Spatial.survival_ratio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.survival_ratio_tendsto

/-- info: 'CollisionTail.Discrete.survival_ratio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.survival_ratio_tendsto

/-- info: 'Saddle.quadratic_error_of_second_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Saddle.quadratic_error_of_second_bound

/-- info: 'CollisionTail.stationary_size_sqrt_gamma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.stationary_size_sqrt_gamma

/-- info: 'CollisionTail.PhaseFamily.hasDerivAt_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.PhaseFamily.hasDerivAt_small

/-- info: 'CollisionTail.PhaseFamily.saddle_height_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.PhaseFamily.saddle_height_error

/-- info: 'CollisionTail.exp_quadratic_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.exp_quadratic_error

/-- info: 'CollisionTail.PhaseFamily.saddle_exponential_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.PhaseFamily.saddle_exponential_error

/-- info: 'CollisionTail.rhoLipschitzConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.rhoLipschitzConstant

/-- info: 'CollisionTail.rhoLipschitzConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.rhoLipschitzConstant_nonneg

/-- info: 'CollisionTail.rho_lipschitz_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.rho_lipschitz_bound

/-- info: 'Saddle.localIntegral_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Saddle.localIntegral_factor

/-- info: 'Saddle.localIntegral_prefactor_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Saddle.localIntegral_prefactor_error

/-- info: 'CollisionTail.DecouplingModel.exact_saddle_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.exact_saddle_error

/-- info: 'CollisionTail.DecouplingModel.leading_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.leading_formula

/-- info: 'CollisionTail.DecouplingModel.leading_gaussian_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.leading_gaussian_error

/-- info: 'CollisionTail.DecouplingModel.local_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.DecouplingModel.local_limit

/-- info: 'CollisionTail.Spatial.exact_saddle_local_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.exact_saddle_local_limit

/-- info: 'CollisionTail.Spatial.corollary_2_13_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.corollary_2_13_paper

/-- info: 'CollisionTail.Discrete.exact_saddle_local_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.exact_saddle_local_limit

/-- info: 'CollisionTail.Discrete.corollary_2_13_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.corollary_2_13_paper

/-- info: 'CollisionTail.harmonicPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.harmonicPolynomial

/-- info: 'CollisionTail.harmonicPolynomial_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.harmonicPolynomial_nonneg

/-- info: 'CollisionTail.positivePolynomial_eval_realRho' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.positivePolynomial_eval_realRho

/-- info: 'CollisionTail.harmonicPolynomial_exponential_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.harmonicPolynomial_exponential_bound

/-- info: 'CollisionTail.Discrete.geometric_harmonicPolynomial_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.geometric_harmonicPolynomial_summable

/-- info: 'CollisionTail.Discrete.geometric_polynomial_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.geometric_polynomial_telescope

/-- info: 'CollisionTail.Discrete.geometric_polynomial_partial_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.geometric_polynomial_partial_sum

/-- info: 'CollisionTail.Discrete.geometric_jump_harmonicPolynomial_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.geometric_jump_harmonicPolynomial_summable

/-- info: 'CollisionTail.Discrete.geometric_polynomial_boundary_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.geometric_polynomial_boundary_tendsto_zero

/-- info: 'CollisionTail.geometricPolynomialMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.geometricPolynomialMoment

/-- info: 'CollisionTail.Discrete.geometricPolynomialMoment_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.geometricPolynomialMoment_succ

/-- info: 'CollisionTail.Discrete.geometricPolynomialMoment_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.geometricPolynomialMoment_zero

/-- info: 'CollisionTail.Discrete.geometricPolynomialMoment_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.geometricPolynomialMoment_hasSum

/-- info: 'CollisionTail.bernoulli_harmonicPolynomial_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.bernoulli_harmonicPolynomial_hasSum

/-- info: 'CountableCauchyBinet.Ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableCauchyBinet.Ordered

/-- info: 'CountableCauchyBinet.liftIncreasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableCauchyBinet.liftIncreasing

/-- info: 'CountableCauchyBinet.liftIncreasing_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableCauchyBinet.liftIncreasing_injective

/-- info: 'CountableCauchyBinet.box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableCauchyBinet.box

/-- info: 'CountableCauchyBinet.mem_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableCauchyBinet.mem_box

/-- info: 'CountableCauchyBinet.box_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableCauchyBinet.box_tendsto

/-- info: 'CountableCauchyBinet.sum_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableCauchyBinet.sum_box

/-- info: 'CountableCauchyBinet.hasSum_of_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableCauchyBinet.hasSum_of_exhaustion

/-- info: 'CountableCauchyBinet.determinant_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CountableCauchyBinet.determinant_comp

/-- info: 'CollisionTail.bernoulliPolynomialMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.bernoulliPolynomialMoment

/-- info: 'CollisionTail.bernoulliPolynomialMoment_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.bernoulliPolynomialMoment_zero

/-- info: 'CollisionTail.bernoulliPolynomialMoment_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.bernoulliPolynomialMoment_succ

/-- info: 'CollisionTail.bernoulliPolynomialMoment_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.bernoulliPolynomialMoment_hasSum

/-- info: 'CollisionTail.bernoulliPolynomialMoment_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.bernoulliPolynomialMoment_det

/-- info: 'CollisionTail.Discrete.geometricPolynomialMoment_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.geometricPolynomialMoment_det

/-- info: 'CollisionTail.mixedPolynomialMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.mixedPolynomialMoment

/-- info: 'CollisionTail.Discrete.mixedPolynomialMoment_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.mixedPolynomialMoment_hasSum

/-- info: 'CollisionTail.Discrete.mixedPolynomialMoment_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.mixedPolynomialMoment_det

/-- info: 'CollisionTail.Discrete.killedStep_h_hasSum_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.killedStep_h_hasSum_ordered

/-- info: 'CollisionTail.Discrete.killedStep_h_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.killedStep_h_hasSum

/-- info: 'WeightedPaths.harmonicWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.harmonicWeight

/-- info: 'WeightedPaths.harmonicWeight_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.harmonicWeight_succ

/-- info: 'WeightedPaths.harmonicWeight_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.harmonicWeight_total

/-- info: 'WeightedPaths.harmonic_endpoint_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.harmonic_endpoint_total

/-- info: 'CollisionTail.Discrete.killedStep_h_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.killedStep_h_nonneg

/-- info: 'CollisionTail.Discrete.harmonic_row_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.harmonic_row_ennreal

/-- info: 'CollisionTail.Discrete.harmonic_path_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.harmonic_path_total

/-- info: 'CollisionTail.Discrete.killed_h_total_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.killed_h_total_ennreal

/-- info: 'CollisionTail.Discrete.killed_h_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.killed_h_nonneg

/-- info: 'CollisionTail.Discrete.killed_h_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.killed_h_hasSum

/-- info: 'CollisionTail.Discrete.doobPathLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.doobPathLaw

/-- info: 'CollisionTail.Discrete.doobPathLaw_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.doobPathLaw_apply

/-- info: 'Bernoulli.historyCountable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Bernoulli.historyCountable

/-- info: 'CollisionTail.Discrete.doobPathDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.doobPathDensity

/-- info: 'CollisionTail.Discrete.doobPathLaw_apply_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.doobPathLaw_apply_density

/-- info: 'CollisionTail.Discrete.doobPathDensity_toReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.doobPathDensity_toReal

/-- info: 'CollisionTail.Discrete.doobPathDensity_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.doobPathDensity_ne_top

/-- info: 'CollisionTail.Discrete.doobPathLaw_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.doobPathLaw_endpoint

/-- info: 'CollisionTail.Discrete.doobPathLaw_eq_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.doobPathLaw_eq_withDensity

/-- info: 'CollisionTail.Discrete.doobPathLaw_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.doobPathLaw_integral

/-- info: 'WeightedPaths.splitHistory' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.splitHistory

/-- info: 'WeightedPaths.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.append

/-- info: 'WeightedPaths.prefixHistory' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.prefixHistory

/-- info: 'WeightedPaths.endpoint_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.endpoint_append

/-- info: 'WeightedPaths.weight_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.weight_append

/-- info: 'WeightedPaths.survives_start' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.survives_start

/-- info: 'WeightedPaths.survives_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.survives_append

/-- info: 'WeightedPaths.harmonicWeight_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.harmonicWeight_append

/-- info: 'WeightedPaths.harmonicWeight_sum_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.harmonicWeight_sum_append

/-- info: 'WeightedPaths.sum_prefix_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.sum_prefix_fiber

/-- info: 'CollisionTail.pmf_toReal_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.pmf_toReal_hasSum

/-- info: 'CollisionTail.probability_mass_scheffe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.probability_mass_scheffe

/-- info: 'CollisionTail.mass_mul_bounded_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.mass_mul_bounded_summable

/-- info: 'CollisionTail.probability_mass_bounded_functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.probability_mass_bounded_functional

/-- info: 'CollisionTail.Discrete.doobPathLaw_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.doobPathLaw_consistent

/-- info: 'WeightedPaths.survivalMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.survivalMass

/-- info: 'WeightedPaths.harmonicWeight_eq_survival_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.harmonicWeight_eq_survival_mul

/-- info: 'WeightedPaths.survivalMass_ne_zero_of_harmonic_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.survivalMass_ne_zero_of_harmonic_total

/-- info: 'WeightedPaths.survivalWeight_sum_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WeightedPaths.survivalWeight_sum_append


/-- info: 'CollisionTail.Discrete.survivalMass_eq_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.survivalMass_eq_probability

/-- info: 'CollisionTail.Discrete.survival_probability_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.survival_probability_pos

/-- info: 'CollisionTail.Discrete.conditionedPathLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.conditionedPathLaw

/-- info: 'CollisionTail.Discrete.conditionedPathLaw_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.conditionedPathLaw_apply

/-- info: 'CollisionTail.Discrete.conditionedPrefixLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.conditionedPrefixLaw

/-- info: 'CollisionTail.Discrete.conditionedPrefixLaw_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.conditionedPrefixLaw_apply

/-- info: 'CollisionTail.Discrete.survivalEvent_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.survivalEvent_measure

/-- info: 'CollisionTail.Discrete.conditionedPathLaw_eq_cond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.conditionedPathLaw_eq_cond

/-- info: 'CollisionTail.Discrete.conditionedPrefixLaw_toReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.conditionedPrefixLaw_toReal

/-- info: 'CollisionTail.Discrete.conditionedPrefixLaw_atom_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.conditionedPrefixLaw_atom_tendsto

/-- info: 'CollisionTail.Discrete.conditionedPrefixLaw_L1_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.conditionedPrefixLaw_L1_tendsto

/-- info: 'CollisionTail.Discrete.conditionedPrefixLaw_integral_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.conditionedPrefixLaw_integral_tendsto

/-- info: 'CollisionTail.Discrete.corollary_1_14_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Discrete.corollary_1_14_paper

/-- info: 'CollisionTail.harmonicLowerRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.harmonicLowerRow

/-- info: 'CollisionTail.harmonic_shear_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.harmonic_shear_det

/-- info: 'CollisionTail.harmonic_row_shift_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.harmonic_row_shift_sum_zero

/-- info: 'CollisionTail.harmonicPolynomial_birth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.harmonicPolynomial_birth

/-- info: 'CollisionTail.h_birth_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.h_birth_difference

/-- info: 'CollisionTail.h_birth_generator_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.h_birth_generator_zero

/-- info: 'CollisionTail.h_zero_of_not_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.h_zero_of_not_injective

/-- info: 'CollisionTail.chamberH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberH

/-- info: 'CollisionTail.chamberH_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberH_nonneg

/-- info: 'CollisionTail.chamberH_jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.chamberH_jump

/-- info: 'CollisionTail.scanStep_chamberH_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.scanStep_chamberH_hasSum

/-- info: 'CollisionTail.scan_harmonic_row_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.scan_harmonic_row_ennreal


/-- info: 'CollisionTail.scan_harmonic_endpoint_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.scan_harmonic_endpoint_total

/-- info: 'CollisionTail.Spatial.killed_h_total_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.killed_h_total_ennreal

/-- info: 'CollisionTail.Spatial.killed_h_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.killed_h_nonneg

/-- info: 'CollisionTail.Spatial.killed_h_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.killed_h_hasSum

/-- info: 'CollisionTail.density_scheffe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.density_scheffe

/-- info: 'CollisionTail.density_mul_bounded_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.density_mul_bounded_integrable

/-- info: 'CollisionTail.density_bounded_functional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.density_bounded_functional

/-- info: 'CollisionTail.endpoint_weight_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.endpoint_weight_lintegral

/-- info: 'CollisionTail.Spatial.PathRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.PathRealization

/-- info: 'CollisionTail.Spatial.PathRealization.doobDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.PathRealization.doobDensity

/-- info: 'CollisionTail.Spatial.PathRealization.doobDensity_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.PathRealization.doobDensity_measurable

/-- info: 'CollisionTail.Spatial.PathRealization.doobDensity_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.PathRealization.doobDensity_ne_top

/-- info: 'CollisionTail.Spatial.PathRealization.doobDensity_toReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.PathRealization.doobDensity_toReal

/-- info: 'CollisionTail.Spatial.PathRealization.doobDensity_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.PathRealization.doobDensity_lintegral

/-- info: 'CollisionTail.Spatial.PathRealization.doobMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.PathRealization.doobMeasure

/-- info: 'CollisionTail.Spatial.PathRealization.doobMeasure_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.PathRealization.doobMeasure_probability

/-- info: 'CollisionTail.Spatial.PathRealization.doobDensity_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.PathRealization.doobDensity_integrable

/-- info: 'CollisionTail.Spatial.PathRealization.doobDensity_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.PathRealization.doobDensity_integral

/-- info: 'CollisionTail.Spatial.PathRealization.doobMeasure_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.PathRealization.doobMeasure_integral

/-- info: 'CollisionTail.Spatial.survival_probability_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.survival_probability_pos

/-- info: 'CollisionTail.Spatial.ConditioningRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization

/-- info: 'CollisionTail.Spatial.ConditioningRealization.conditionedLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.conditionedLaw

/-- info: 'CollisionTail.Spatial.ConditioningRealization.conditionedLaw_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.conditionedLaw_probability

/-- info: 'CollisionTail.Spatial.ConditioningRealization.futureDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.futureDensity

/-- info: 'CollisionTail.Spatial.ConditioningRealization.futureDensity_measurable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.futureDensity_measurable

/-- info: 'CollisionTail.Spatial.ConditioningRealization.futureDensity_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.futureDensity_ne_top

/-- info: 'CollisionTail.Spatial.ConditioningRealization.conditionedLaw_eq_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.conditionedLaw_eq_withDensity

/-- info: 'CollisionTail.Spatial.ConditioningRealization.futureDensity_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.futureDensity_lintegral

/-- info: 'CollisionTail.Spatial.ConditioningRealization.futureDensity_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.futureDensity_integrable

/-- info: 'CollisionTail.Spatial.ConditioningRealization.futureDensity_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.futureDensity_integral

/-- info: 'CollisionTail.Spatial.ConditioningRealization.futureDensity_toReal_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.futureDensity_toReal_tendsto

/-- info: 'CollisionTail.Spatial.ConditioningRealization.normalizedRealDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.normalizedRealDensity

/-- info: 'CollisionTail.Spatial.ConditioningRealization.normalizedRealDensity_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.normalizedRealDensity_nonneg

/-- info: 'CollisionTail.Spatial.ConditioningRealization.normalizedRealDensity_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.normalizedRealDensity_integrable

/-- info: 'CollisionTail.Spatial.ConditioningRealization.normalizedRealDensity_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.normalizedRealDensity_integral

/-- info: 'CollisionTail.Spatial.ConditioningRealization.normalizedRealDensity_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.normalizedRealDensity_tendsto

/-- info: 'CollisionTail.Spatial.ConditioningRealization.density_L1_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.density_L1_tendsto

/-- info: 'CollisionTail.Spatial.ConditioningRealization.conditionedLaw_integral_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.ConditioningRealization.conditionedLaw_integral_tendsto

/-- info: 'CollisionTail.Spatial.corollary_1_14_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.corollary_1_14_paper

/-- info: 'CollisionTail.probabilityMeasure_eq_of_bounded_integrals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.probabilityMeasure_eq_of_bounded_integrals

/-- info: 'CollisionTail.Spatial.doobMeasure_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollisionTail.Spatial.doobMeasure_consistent
