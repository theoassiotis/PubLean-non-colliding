module
public import Bernoulli.CoordinateLimits

/-! Corollary 1.21 with the exact inclusive reciprocal-rate vector,
nearest-integer center, and the paper's two limiting density factors. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous
open scoped NNReal
namespace CollisionTail

noncomputable def Spatial.reciprocalVector (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (t : ℝ≥0) (y : Fin N → ℕ) : EuclideanSpace ℝ (Fin N) :=
  CollisionTail.reciprocalVector (E.scales C) t y

theorem Spatial.reciprocalVector_apply (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (t : ℝ≥0) (y : Fin N → ℕ) (i : Fin N) :
    E.reciprocalVector C t y i =
      ((∑ k ∈ Finset.range (y i + 1), (E.rate k)⁻¹) - C.Λ * (E.scales C).centre t) /
        (E.scales C).sigma t := rfl

theorem Spatial.corollary_1_21_free (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.reciprocalVector C t y) ∂(E.gaussianModel C).productLaw t x) -
        ∫ u, F u ∂standardGaussianMeasure N| ≤ K * (E.scales C).psiG t :=
  (E.gaussianModel C).reciprocal_free_limit x F B L hB hF hL

theorem Spatial.corollary_1_21_conditioned (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      IsProbabilityMeasure ((E.karlinMcGregorModel C).conditionedEndpointMeasure t x) ∧
      |(∫ y, F (E.reciprocalVector C t y)
          ∂(E.karlinMcGregorModel C).conditionedEndpointMeasure t x) -
        ∫ u, F u ∂goeMeasure N| ≤ K * (E.scales C).psiG t := by
  obtain ⟨T₀, K, hK, ht⟩ := (E.karlinMcGregorModel C).reciprocal_conditioned_limit x hx F B L hB hF hL
  refine ⟨T₀, K, hK, fun t hT => ?_⟩
  obtain ⟨hs, hb⟩ := ht t hT
  refine ⟨(E.karlinMcGregorModel C).conditionedEndpointMeasure_probability t x hs, ?_⟩
  simpa only [KarlinMcGregorModel.conditionedExpectationReal, integral_goeMeasure,
    E.karlinMcGregorModel_scales C, reciprocalVector] using hb

/-- Both inequalities of Corollary 1.21, with their literal paper densities. -/
theorem Spatial.corollary_1_21_paper (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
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
          K * (E.scales C).psiG t) := by
  constructor
  · simpa only [integral_standardGaussianMeasure_real] using E.corollary_1_21_free C x F B L hB hF hL
  · obtain ⟨T₀, K, hK, ht⟩ := (E.karlinMcGregorModel C).reciprocal_conditioned_limit x hx F B L hB hF hL
    refine ⟨T₀, K, hK, fun t hT => ?_⟩
    simpa only [KarlinMcGregorModel.conditionedExpectationReal, goeExpectation_eq_paper,
      E.karlinMcGregorModel_scales C, reciprocalVector] using (ht t hT).2

noncomputable def Discrete.reciprocalVector (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (t : ℕ) (y : Fin N → ℕ) : EuclideanSpace ℝ (Fin N) :=
  CollisionTail.reciprocalVector (E.scales C) t y

theorem Discrete.reciprocalVector_apply (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (t : ℕ) (y : Fin N → ℕ) (i : Fin N) :
    E.reciprocalVector C t y i =
      ((∑ k ∈ Finset.range (y i + 1), (E.rate k)⁻¹) - C.Λ * (E.scales C).centre t) /
        (E.scales C).sigma t := rfl

theorem Discrete.corollary_1_21_free (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.reciprocalVector C t y) ∂(E.gaussianModel C).productLaw t x) -
        ∫ u, F u ∂standardGaussianMeasure N| ≤ K * (E.scales C).psiG t :=
  (E.gaussianModel C).reciprocal_free_limit x F B L hB hF hL

theorem Discrete.corollary_1_21_conditioned (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      IsProbabilityMeasure ((E.karlinMcGregorModel C).conditionedEndpointMeasure t x) ∧
      |(∫ y, F (E.reciprocalVector C t y)
          ∂(E.karlinMcGregorModel C).conditionedEndpointMeasure t x) -
        ∫ u, F u ∂goeMeasure N| ≤ K * (E.scales C).psiG t := by
  obtain ⟨T₀, K, hK, ht⟩ := (E.karlinMcGregorModel C).reciprocal_conditioned_limit x hx F B L hB hF hL
  refine ⟨T₀, K, hK, fun t hT => ?_⟩
  obtain ⟨hs, hb⟩ := ht t hT
  refine ⟨(E.karlinMcGregorModel C).conditionedEndpointMeasure_probability t x hs, ?_⟩
  simpa only [KarlinMcGregorModel.conditionedExpectationReal, integral_goeMeasure,
    E.karlinMcGregorModel_scales C, reciprocalVector] using hb

/-- Both inequalities of Corollary 1.21, with their literal paper densities. -/
theorem Discrete.corollary_1_21_paper (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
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
          K * (E.scales C).psiG t) := by
  constructor
  · simpa only [integral_standardGaussianMeasure_real] using E.corollary_1_21_free C x F B L hB hF hL
  · obtain ⟨T₀, K, hK, ht⟩ := (E.karlinMcGregorModel C).reciprocal_conditioned_limit x hx F B L hB hF hL
    refine ⟨T₀, K, hK, fun t hT => ?_⟩
    simpa only [KarlinMcGregorModel.conditionedExpectationReal, goeExpectation_eq_paper,
      E.karlinMcGregorModel_scales C, reciprocalVector] using (ht t hT).2

end CollisionTail
