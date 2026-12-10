/- Run with lake env lean from the project root after Lake builds the imports. -/
import Bernoulli.AdmissibleContours
import Bernoulli.AsymptoticEnvironment
import Bernoulli.ChamberVandermonde
import Bernoulli.CharacteristicPolynomial
import Bernoulli.CompactDescent
import Bernoulli.ConditionalPathAtoms
import Bernoulli.ContinuousPathLocalization
import Bernoulli.ContinuousTime
import Bernoulli.Corollary121Paper
import Bernoulli.Corollary213Paper
import Bernoulli.DescentCircleRegimes
import Bernoulli.DeterministicScales
import Bernoulli.DiscreteCorollary114
import Bernoulli.EndpointRegimes
import Bernoulli.GOELaw
import Bernoulli.GaussianCollisionTwo
import Bernoulli.GaussianVandermondeLimit
import Bernoulli.GaussianVandermondeNormalization
import Bernoulli.GeneralContours
import Bernoulli.GeometricNoncollision
import Bernoulli.HarmonicPositivity
import Bernoulli.KilledExtensionComparison
import Bernoulli.Lemma39
import Bernoulli.Lemma39Regimes
import Bernoulli.Lemma41
import Bernoulli.LocalDescentProperties
import Bernoulli.LocalDescentRegimes
import Bernoulli.MixedContour
import Bernoulli.MixedEigenfunction
import Bernoulli.MixedNoncollision
import Bernoulli.MixedPaths
import Bernoulli.MixedProbability
import Bernoulli.MixedStep
import Bernoulli.Noncollision
import Bernoulli.PathRealization
import Bernoulli.PhaseProperties
import Bernoulli.PhaseRegimes
import Bernoulli.Proposition211
import Bernoulli.Proposition310
import Bernoulli.Proposition310Paper
import Bernoulli.Proposition32
import Bernoulli.Proposition33
import Bernoulli.Proposition34
import Bernoulli.Proposition35
import Bernoulli.Proposition36
import Bernoulli.Proposition42
import Bernoulli.Proposition42Paper
import Bernoulli.PureBirthContour
import Bernoulli.PureBirthIndependence
import Bernoulli.PureBirthKilled
import Bernoulli.PureBirthPaths
import Bernoulli.PureBirthSemigroup
import Bernoulli.PureBirthTimes
import Bernoulli.ShiftedScales
import Bernoulli.Single
import Bernoulli.Spatial
import Bernoulli.SpatialConditioning
import Bernoulli.SpatialCorollary114
import Bernoulli.SpatialDoobLaw
import Bernoulli.SpliceRegimes
import Bernoulli.StationaryEventualUniqueness
import Bernoulli.StationaryPaperSelection
import Bernoulli.StationaryPoint
import Bernoulli.StationaryRegimes
import Bernoulli.SurvivalRatio
import Bernoulli.Theorem113Paper
import Bernoulli.Theorem113Small
import Bernoulli.Theorem120Paper

#print CollisionTail.Bounds
#print CollisionTail.Spatial
#print CollisionTail.Discrete
#print CollisionTail.Cesaro
#print CollisionTail.ScaleData
#print CollisionTail.ScaleData.centre
#print CollisionTail.ScaleData.variance
#print CollisionTail.ScaleData.sigma
#print CollisionTail.ScaleData.gamma
#print CollisionTail.ScaleData.psiG
#print CollisionTail.Discrete.shift
#print CollisionTail.Spatial.shiftedScales
#print CollisionTail.Discrete.shiftedScales
#print CollisionTail.ShiftedScaleComparison
#print Inhomogeneous.rho
#print Inhomogeneous.h
#print CollisionTail.realChamber
#print CollisionTail.vandermonde
#print CollisionTail.goeMeasure
#print CollisionTail.Spatial.PathRealization
#print CollisionTail.Spatial.ConditioningRealization
#print CollisionTail.Spatial.paperStationaryPoint
#print CollisionTail.Discrete.paperStationaryPoint
#print Mixed.Environment
#print Mixed.SurvivesStep
#print Mixed.killed
#print Mixed.transition
#print PureBirth.Environment
#print PureBirth.killed
#print PureBirth.transition
#print PureBirth.killedLaw
#print PureBirth.jointPathLaw

#check @Bernoulli.proposition_3_1
#print axioms Bernoulli.proposition_3_1
#check @Bernoulli.proposition_3_1_kernel
#print axioms Bernoulli.proposition_3_1_kernel
#check @Bernoulli.lemma_3_8
#print axioms Bernoulli.lemma_3_8
#check @Geometric.one_step_lemma_3_8
#print axioms Geometric.one_step_lemma_3_8
#check @Mixed.survives_iff_collision_rules
#print axioms Mixed.survives_iff_collision_rules
#check @Mixed.lemma_3_8
#print axioms Mixed.lemma_3_8
#check @Mixed.lemma_3_8_probability
#print axioms Mixed.lemma_3_8_probability
#check @Mixed.proposition_3_1
#print axioms Mixed.proposition_3_1
#check @Mixed.proposition_3_1_paper
#print axioms Mixed.proposition_3_1_paper
#check @PureBirth.proposition_3_1
#print axioms PureBirth.proposition_3_1
#check @PureBirth.flow_hasDerivAt_zero
#print axioms PureBirth.flow_hasDerivAt_zero
#check @PureBirth.generatorMatrix_apply
#print axioms PureBirth.generatorMatrix_apply
#check @PureBirth.kernel_ceiling_independent
#print axioms PureBirth.kernel_ceiling_independent
#check @PureBirth.survives_iff_all_real_times
#print axioms PureBirth.survives_iff_all_real_times
#check @PureBirth.lemma_3_8
#print axioms PureBirth.lemma_3_8
#check @PureBirth.lemma_3_8_probability
#print axioms PureBirth.lemma_3_8_probability
#check @PureBirth.jointLaw_eq_pi
#print axioms PureBirth.jointLaw_eq_pi
#check @Inhomogeneous.h_eq_derivative_determinant
#print axioms Inhomogeneous.h_eq_derivative_determinant
#check @Inhomogeneous.h_pos
#print axioms Inhomogeneous.h_pos
#check @Mixed.proposition_2_1
#print axioms Mixed.proposition_2_1
#check @Mixed.proposition_2_1_probability
#print axioms Mixed.proposition_2_1_probability
#check @PureBirth.proposition_2_1
#print axioms PureBirth.proposition_2_1
#check @CollisionTail.Discrete.proposition_2_1_circle
#print axioms CollisionTail.Discrete.proposition_2_1_circle
#check @CollisionTail.Discrete.proposition_2_1
#print axioms CollisionTail.Discrete.proposition_2_1
#check @CollisionTail.Spatial.proposition_2_1
#print axioms CollisionTail.Spatial.proposition_2_1
#check @CollisionTail.Discrete.proposition_2_1_contour
#print axioms CollisionTail.Discrete.proposition_2_1_contour
#check @CollisionTail.Discrete.proposition_2_1_probability
#print axioms CollisionTail.Discrete.proposition_2_1_probability
#check @CollisionTail.Spatial.proposition_2_1_contour
#print axioms CollisionTail.Spatial.proposition_2_1_contour
#check @CollisionTail.PhaseFamily.proposition_2_3
#print axioms CollisionTail.PhaseFamily.proposition_2_3
#check @CollisionTail.Spatial.proposition_2_3
#print axioms CollisionTail.Spatial.proposition_2_3
#check @CollisionTail.Discrete.proposition_2_3
#print axioms CollisionTail.Discrete.proposition_2_3
#check @CollisionTail.PhaseFamily.proposition_2_4
#print axioms CollisionTail.PhaseFamily.proposition_2_4
#check @CollisionTail.Spatial.proposition_2_4
#print axioms CollisionTail.Spatial.proposition_2_4
#check @CollisionTail.Discrete.proposition_2_4
#print axioms CollisionTail.Discrete.proposition_2_4
#check @Descent.proposition_2_6
#print axioms Descent.proposition_2_6
#check @Descent.proposition_2_6_both
#print axioms Descent.proposition_2_6_both
#check @Descent.proposition_2_6_left_only
#print axioms Descent.proposition_2_6_left_only
#check @Descent.proposition_2_6_right_only
#print axioms Descent.proposition_2_6_right_only
#check @CollisionTail.Spatial.proposition_2_7
#print axioms CollisionTail.Spatial.proposition_2_7
#check @CollisionTail.Discrete.proposition_2_7
#print axioms CollisionTail.Discrete.proposition_2_7
#check @CollisionTail.PhaseFamily.proposition_2_8
#print axioms CollisionTail.PhaseFamily.proposition_2_8
#check @CollisionTail.Spatial.proposition_2_8
#print axioms CollisionTail.Spatial.proposition_2_8
#check @CollisionTail.Discrete.proposition_2_8
#print axioms CollisionTail.Discrete.proposition_2_8
#check @CollisionTail.corollary_2_9
#print axioms CollisionTail.corollary_2_9
#check @CollisionTail.Spatial.corollary_2_9
#print axioms CollisionTail.Spatial.corollary_2_9
#check @CollisionTail.Discrete.corollary_2_9
#print axioms CollisionTail.Discrete.corollary_2_9
#check @CollisionTail.Spatial.lemma_2_10_certificate
#print axioms CollisionTail.Spatial.lemma_2_10_certificate
#check @CollisionTail.Spatial.lemma_2_10
#print axioms CollisionTail.Spatial.lemma_2_10
#check @CollisionTail.Discrete.lemma_2_10
#print axioms CollisionTail.Discrete.lemma_2_10
#check @CollisionTail.Discrete.lemma_2_10_regular
#print axioms CollisionTail.Discrete.lemma_2_10_regular
#check @CollisionTail.Spatial.lemma_2_10_eventually
#print axioms CollisionTail.Spatial.lemma_2_10_eventually
#check @CollisionTail.Discrete.lemma_2_10_eventually
#print axioms CollisionTail.Discrete.lemma_2_10_eventually
#check @CollisionTail.DecouplingModel.proposition_2_11
#print axioms CollisionTail.DecouplingModel.proposition_2_11
#check @CollisionTail.Spatial.proposition_2_11
#print axioms CollisionTail.Spatial.proposition_2_11
#check @CollisionTail.Discrete.proposition_2_11
#print axioms CollisionTail.Discrete.proposition_2_11
#check @CollisionTail.Spatial.proposition_3_2
#print axioms CollisionTail.Spatial.proposition_3_2
#check @CollisionTail.Discrete.proposition_3_2
#print axioms CollisionTail.Discrete.proposition_3_2
#check @CollisionTail.Discrete.proposition_3_3_ae
#print axioms CollisionTail.Discrete.proposition_3_3_ae
#check @CollisionTail.Spatial.proposition_3_3_ae
#print axioms CollisionTail.Spatial.proposition_3_3_ae
#check @CollisionTail.Discrete.proposition_3_3
#print axioms CollisionTail.Discrete.proposition_3_3
#check @CollisionTail.Spatial.proposition_3_3
#print axioms CollisionTail.Spatial.proposition_3_3
#check @CollisionTail.Spatial.proposition_3_4_183
#print axioms CollisionTail.Spatial.proposition_3_4_183
#check @CollisionTail.Discrete.proposition_3_4_183
#print axioms CollisionTail.Discrete.proposition_3_4_183
#check @CollisionTail.Spatial.proposition_3_4_184
#print axioms CollisionTail.Spatial.proposition_3_4_184
#check @CollisionTail.Discrete.proposition_3_4_184
#print axioms CollisionTail.Discrete.proposition_3_4_184
#check @CollisionTail.Spatial.proposition_3_4_183_paper
#print axioms CollisionTail.Spatial.proposition_3_4_183_paper
#check @CollisionTail.Discrete.proposition_3_4_183_paper
#print axioms CollisionTail.Discrete.proposition_3_4_183_paper
#check @CollisionTail.Spatial.proposition_3_4_184_paper
#print axioms CollisionTail.Spatial.proposition_3_4_184_paper
#check @CollisionTail.Discrete.proposition_3_4_184_paper
#print axioms CollisionTail.Discrete.proposition_3_4_184_paper
#check @CollisionTail.GaussianModel.proposition_3_5
#print axioms CollisionTail.GaussianModel.proposition_3_5
#check @CollisionTail.Spatial.proposition_3_5
#print axioms CollisionTail.Spatial.proposition_3_5
#check @CollisionTail.Discrete.proposition_3_5
#print axioms CollisionTail.Discrete.proposition_3_5
#check @CollisionTail.Spatial.proposition_3_6
#print axioms CollisionTail.Spatial.proposition_3_6
#check @CollisionTail.Discrete.proposition_3_6
#print axioms CollisionTail.Discrete.proposition_3_6
#check @CollisionTail.Spatial.proposition_3_6_events
#print axioms CollisionTail.Spatial.proposition_3_6_events
#check @CollisionTail.Discrete.proposition_3_6_events
#print axioms CollisionTail.Discrete.proposition_3_6_events
#check @Inhomogeneous.lemma_3_9_finite
#print axioms Inhomogeneous.lemma_3_9_finite
#check @Inhomogeneous.lemma_3_9
#print axioms Inhomogeneous.lemma_3_9
#check @CollisionTail.DecouplingModel.lemma_3_9
#print axioms CollisionTail.DecouplingModel.lemma_3_9
#check @CollisionTail.Spatial.lemma_3_9
#print axioms CollisionTail.Spatial.lemma_3_9
#check @CollisionTail.Discrete.lemma_3_9
#print axioms CollisionTail.Discrete.lemma_3_9
#check @CollisionTail.KarlinMcGregorModel.proposition_3_10
#print axioms CollisionTail.KarlinMcGregorModel.proposition_3_10
#check @CollisionTail.Spatial.proposition_3_10
#print axioms CollisionTail.Spatial.proposition_3_10
#check @CollisionTail.Discrete.proposition_3_10
#print axioms CollisionTail.Discrete.proposition_3_10
#check @CollisionTail.KarlinMcGregorModel.proposition_3_10_with
#print axioms CollisionTail.KarlinMcGregorModel.proposition_3_10_with
#check @CollisionTail.KarlinMcGregorModel.proposition_3_10_real_with
#print axioms CollisionTail.KarlinMcGregorModel.proposition_3_10_real_with
#check @CollisionTail.Spatial.proposition_3_10_paper
#print axioms CollisionTail.Spatial.proposition_3_10_paper
#check @CollisionTail.Discrete.proposition_3_10_paper
#print axioms CollisionTail.Discrete.proposition_3_10_paper
#check @CollisionTail.gaussianCollisionConstant_eq_collisionConstant_of_le_two
#print axioms CollisionTail.gaussianCollisionConstant_eq_collisionConstant_of_le_two
#check @CollisionTail.Spatial.theorem_1_13_of_le_two
#print axioms CollisionTail.Spatial.theorem_1_13_of_le_two
#check @CollisionTail.Discrete.theorem_1_13_of_le_two
#print axioms CollisionTail.Discrete.theorem_1_13_of_le_two
#check @CollisionTail.gaussianCollisionConstant_eq_collisionConstant
#print axioms CollisionTail.gaussianCollisionConstant_eq_collisionConstant
#check @CollisionTail.Spatial.theorem_1_13
#print axioms CollisionTail.Spatial.theorem_1_13
#check @CollisionTail.Discrete.theorem_1_13
#print axioms CollisionTail.Discrete.theorem_1_13
#check @CollisionTail.Spatial.theorem_1_13_paper
#print axioms CollisionTail.Spatial.theorem_1_13_paper
#check @CollisionTail.Discrete.theorem_1_13_paper
#print axioms CollisionTail.Discrete.theorem_1_13_paper
#check @CollisionTail.goeExpectation_eq_paper
#print axioms CollisionTail.goeExpectation_eq_paper
#check @CollisionTail.KarlinMcGregorModel.proposition_4_2_with
#print axioms CollisionTail.KarlinMcGregorModel.proposition_4_2_with
#check @CollisionTail.Spatial.proposition_4_2
#print axioms CollisionTail.Spatial.proposition_4_2
#check @CollisionTail.Discrete.proposition_4_2
#print axioms CollisionTail.Discrete.proposition_4_2
#check @CollisionTail.KarlinMcGregorModel.conditionedEndpointMeasure_eq_cond_map
#print axioms CollisionTail.KarlinMcGregorModel.conditionedEndpointMeasure_eq_cond_map
#check @CollisionTail.Spatial.proposition_4_2_probability
#print axioms CollisionTail.Spatial.proposition_4_2_probability
#check @CollisionTail.Discrete.proposition_4_2_probability
#print axioms CollisionTail.Discrete.proposition_4_2_probability
#check @CollisionTail.Spatial.proposition_4_2_paper
#print axioms CollisionTail.Spatial.proposition_4_2_paper
#check @CollisionTail.Discrete.proposition_4_2_paper
#print axioms CollisionTail.Discrete.proposition_4_2_paper
#check @CollisionTail.Spatial.theorem_1_20_ae
#print axioms CollisionTail.Spatial.theorem_1_20_ae
#check @CollisionTail.Discrete.theorem_1_20_ae
#print axioms CollisionTail.Discrete.theorem_1_20_ae
#check @CollisionTail.Spatial.theorem_1_20_free
#print axioms CollisionTail.Spatial.theorem_1_20_free
#check @CollisionTail.Spatial.theorem_1_20_free_paper
#print axioms CollisionTail.Spatial.theorem_1_20_free_paper
#check @CollisionTail.Discrete.theorem_1_20_free
#print axioms CollisionTail.Discrete.theorem_1_20_free
#check @CollisionTail.Discrete.theorem_1_20_free_paper
#print axioms CollisionTail.Discrete.theorem_1_20_free_paper
#check @CollisionTail.Spatial.theorem_1_20_paper
#print axioms CollisionTail.Spatial.theorem_1_20_paper
#check @CollisionTail.Discrete.theorem_1_20_paper
#print axioms CollisionTail.Discrete.theorem_1_20_paper
#check @CollisionTail.Spatial.corollary_1_21_free
#print axioms CollisionTail.Spatial.corollary_1_21_free
#check @CollisionTail.Spatial.corollary_1_21_conditioned
#print axioms CollisionTail.Spatial.corollary_1_21_conditioned
#check @CollisionTail.Spatial.corollary_1_21_paper
#print axioms CollisionTail.Spatial.corollary_1_21_paper
#check @CollisionTail.Discrete.corollary_1_21_free
#print axioms CollisionTail.Discrete.corollary_1_21_free
#check @CollisionTail.Discrete.corollary_1_21_conditioned
#print axioms CollisionTail.Discrete.corollary_1_21_conditioned
#check @CollisionTail.Discrete.corollary_1_21_paper
#print axioms CollisionTail.Discrete.corollary_1_21_paper
#check @CollisionTail.Spatial.lemma_4_1_paper
#print axioms CollisionTail.Spatial.lemma_4_1_paper
#check @CollisionTail.Discrete.lemma_4_1_paper
#print axioms CollisionTail.Discrete.lemma_4_1_paper
#check @CollisionTail.Spatial.survival_ratio_tendsto
#print axioms CollisionTail.Spatial.survival_ratio_tendsto
#check @CollisionTail.Discrete.survival_ratio_tendsto
#print axioms CollisionTail.Discrete.survival_ratio_tendsto
#check @CollisionTail.Spatial.exact_saddle_local_limit
#print axioms CollisionTail.Spatial.exact_saddle_local_limit
#check @CollisionTail.Spatial.corollary_2_13_paper
#print axioms CollisionTail.Spatial.corollary_2_13_paper
#check @CollisionTail.Discrete.exact_saddle_local_limit
#print axioms CollisionTail.Discrete.exact_saddle_local_limit
#check @CollisionTail.Discrete.corollary_2_13_paper
#print axioms CollisionTail.Discrete.corollary_2_13_paper
#check @CollisionTail.Discrete.corollary_1_14_paper
#print axioms CollisionTail.Discrete.corollary_1_14_paper
#check @CollisionTail.Spatial.corollary_1_14_paper
#print axioms CollisionTail.Spatial.corollary_1_14_paper

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set Inhomogeneous
open scoped Topology NNReal ENNReal
namespace CollisionTail

example (E : Spatial) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |PureBirth.survivalProbability E.toPureBirth t x - collisionConstant N * h E.rate x *
        (E.scales C).sigma t ^ (-(collisionDegree N : ℝ))| ≤
        K * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ)) * (E.scales C).psiG t :=
  @Spatial.theorem_1_13_paper E C N x hx

example (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |Mixed.survivalProbability E.toMixed 0 t x - collisionConstant N * h E.rate x *
        (E.scales C).sigma t ^ (-(collisionDegree N : ℝ))| ≤
        K * (E.scales C).sigma t ^ (-(collisionDegree N : ℝ)) * (E.scales C).psiG t :=
  @Discrete.theorem_1_13_paper E C N x hx

example {Ω : Type} [MeasurableSpace Ω]
    (E : Spatial) (C : Cesaro E.rate) {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → Fin N → ℕ)
    (P : ∀ i, HasEndpointLaws μ (fun t ω => X t ω i) (fun t => PureBirth.law E.toPureBirth t (x i)))
    (J : ∀ i, HasUnitBirthTransitions E μ (fun t ω => X t ω i))
    (hmono : ∀ i, ∀ᵐ ω ∂μ, Monotone (fun t => X t ω i))
    (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    (μ {ω | ∃ T₀ : ℝ≥0, ∀ t ≥ T₀, ∀ i, E.uniquePaperStationaryPoint t (X t ω i)} = 1) ∧
    (∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.paperStationaryVector C t y) ∂(E.gaussianModel C).productLaw t x) -
        (1 / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
          ∫ u, F u * Real.exp (-‖u‖ ^ 2 / 2)| ≤ K * (E.scales C).psiG t) ∧
    (∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.paperStationaryVector C t y)
          ∂(E.karlinMcGregorModel C).conditionedEndpointMeasure t x) -
        ((N.factorial : ℝ) / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
        (∏ i : Fin N, Real.Gamma (3 / 2) / Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2)) *
        ∫ u in realChamber N, F u * vandermonde u * Real.exp (-‖u‖ ^ 2 / 2)| ≤
          K * (E.scales C).psiG t) :=
  @Spatial.theorem_1_20_paper Ω ‹MeasurableSpace Ω› E C N x hx μ ‹IsProbabilityMeasure μ› X P J hmono F B L hB hF hL

example {Ω : Type} [MeasurableSpace Ω]
    (E : Discrete) (C : Cesaro E.rate) {N : ℕ} (x : Fin N → ℕ) (hx : StrictMono x)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → Fin N → ℕ)
    (P : ∀ i, HasEndpointLaws μ (fun t ω => X t ω i)
      (fun t => (Mixed.endpointLaw E.toMixed 0 t (x i)).toMeasure))
    (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    (μ {ω | ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ i, E.uniquePaperStationaryPoint t (X t ω i)} = 1) ∧
    (∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.paperStationaryVector C t y) ∂(E.gaussianModel C).productLaw t x) -
        (1 / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
          ∫ u, F u * Real.exp (-‖u‖ ^ 2 / 2)| ≤ K * (E.scales C).psiG t) ∧
    (∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.paperStationaryVector C t y)
          ∂(E.karlinMcGregorModel C).conditionedEndpointMeasure t x) -
        ((N.factorial : ℝ) / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
        (∏ i : Fin N, Real.Gamma (3 / 2) / Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2)) *
        ∫ u in realChamber N, F u * vandermonde u * Real.exp (-‖u‖ ^ 2 / 2)| ≤
          K * (E.scales C).psiG t) :=
  @Discrete.theorem_1_20_paper Ω ‹MeasurableSpace Ω› E C N x hx μ ‹IsProbabilityMeasure μ› X P F B L hB hF hL

example (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    (∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.reciprocalVector C t y) ∂(E.gaussianModel C).productLaw t x) -
        (1 / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
          ∫ u, F u * Real.exp (-‖u‖ ^ 2 / 2)| ≤ K * (E.scales C).psiG t) ∧
    (∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.reciprocalVector C t y)
          ∂(E.karlinMcGregorModel C).conditionedEndpointMeasure t x) -
        ((N.factorial : ℝ) / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
        (∏ i : Fin N, Real.Gamma (3 / 2) / Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2)) *
        ∫ u in realChamber N, F u * vandermonde u * Real.exp (-‖u‖ ^ 2 / 2)| ≤
          K * (E.scales C).psiG t) :=
  @Spatial.corollary_1_21_paper E C N x hx F B L hB hF hL

example (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    (∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.reciprocalVector C t y) ∂(E.gaussianModel C).productLaw t x) -
        (1 / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
          ∫ u, F u * Real.exp (-‖u‖ ^ 2 / 2)| ≤ K * (E.scales C).psiG t) ∧
    (∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.reciprocalVector C t y)
          ∂(E.karlinMcGregorModel C).conditionedEndpointMeasure t x) -
        ((N.factorial : ℝ) / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
        (∏ i : Fin N, Real.Gamma (3 / 2) / Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2)) *
        ∫ u in realChamber N, F u * vandermonde u * Real.exp (-‖u‖ ^ 2 / 2)| ≤
          K * (E.scales C).psiG t) :=
  @Discrete.corollary_1_21_paper E C N x hx F B L hB hF hL

example (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (T : ℕ) (x : Fin N → ℕ) (hx : StrictMono x)
    [MeasurableSpace (Bernoulli.History (Fin N → ℕ) T)]
    [MeasurableSingletonClass (Bernoulli.History (Fin N → ℕ) T)]
    (F : Bernoulli.History (Fin N → ℕ) T → ℝ) (B : ℝ) (hF : ∀ p, |F p| ≤ B) :
    (∫ p, F p ∂(E.doobPathLaw 0 T x hx).toMeasure) =
      (∫ p, if WeightedPaths.Survives StrictMono (Mixed.SurvivesStep E.toMixed) id 0 x p then
        (h E.rate (WeightedPaths.endpoint id x p) / h E.rate x) * F p else 0
        ∂(Mixed.jointPathLaw E.toMixed 0 T x).toMeasure) ∧
    Tendsto (fun s => ∫ p, F p ∂(E.conditionedPrefixLaw 0 T (s - T) x hx).toMeasure)
      atTop (𝓝 (∫ p, F p ∂(E.doobPathLaw 0 T x hx).toMeasure)) :=
  @Discrete.corollary_1_14_paper E C N T x hx inferInstance inferInstance F B hF

example (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (T : ℝ≥0) (x : Fin N → ℕ) (hx : StrictMono x) {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : E.ConditioningRealization T x Ω Ξ)
    (F : Ω → ℝ) (hFm : Measurable F) (B : ℝ) (hF : ∀ ω, |F ω| ≤ B) :
    IsProbabilityMeasure P.toPathRealization.doobMeasure ∧
    (∫ ω, F ω ∂P.toPathRealization.doobMeasure) =
      (∫ ω, if ω ∈ P.survives then (h E.rate (P.endpoint ω) / h E.rate x) * F ω else 0 ∂P.law) ∧
    Tendsto (fun s => ∫ ω, F ω ∂P.conditionedLaw s) atTop
      (𝓝 (∫ ω, F ω ∂P.toPathRealization.doobMeasure)) := by
  apply @Spatial.corollary_1_14_paper <;> assumption

-- The standing (A1) fields supply the exact inputs of the mixed identity (146).
example (E : Discrete) (s x : ℕ) (w : ℂ)
    (hw : ‖w - (E.bounds.L : ℂ)‖ < E.bounds.L + E.bounds.U⁻¹) :
    (∫ y, Inhomogeneous.rho E.rate y w ∂(Mixed.endpointLaw E.toMixed 0 s x).toMeasure) =
      Inhomogeneous.rho E.rate x w * ∏ t ∈ Finset.range s,
        (1 - (E.alpha t : ℂ) * w) ^ (1 - Mixed.tau E.toMixed t) /
          (1 + (E.beta t : ℂ) * w) ^ Mixed.tau E.toMixed t :=
  Mixed.proposition_3_1_paper E.toMixed s x w E.bounds.L E.bounds.B₁ E.bounds.U
    E.bounds.U_pos (fun i => (E.rate_lower i).le) (fun i => (E.rate_upper i).le)
    (fun i => (E.beta_upper i).le) hw

end CollisionTail
