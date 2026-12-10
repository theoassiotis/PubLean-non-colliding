module
public import Bernoulli.Proposition42
public import Bernoulli.ConditionalPathAtoms

/-! Equation (261), with the actual conditional endpoint law, the paper's
stationary selection, and the literal ordered GOE density normalization. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous
open scoped NNReal
namespace CollisionTail

/-- Proposition 4.2 as an expectation under two probability laws. -/
theorem Spatial.proposition_4_2_probability (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      IsProbabilityMeasure ((E.karlinMcGregorModel C).conditionedEndpointMeasure t x) ∧
      |(∫ y, F (E.paperStationaryVector C t y)
          ∂(E.karlinMcGregorModel C).conditionedEndpointMeasure t x) - ∫ u, F u ∂goeMeasure N| ≤
        K * (E.scales C).psiG t := by
  obtain ⟨T₀, K, hK, ht⟩ := E.proposition_4_2 C x hx F B L hB hF hL
  refine ⟨T₀, K, hK, fun t hT => ?_⟩
  obtain ⟨hs, hb⟩ := ht t hT
  refine ⟨E.conditionedEndpointMeasure_probability C t x hs, ?_⟩
  simpa only [KarlinMcGregorModel.conditionedExpectationReal, integral_goeMeasure] using hb

theorem Discrete.proposition_4_2_probability (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      IsProbabilityMeasure ((E.karlinMcGregorModel C).conditionedEndpointMeasure t x) ∧
      |(∫ y, F (E.paperStationaryVector C t y)
          ∂(E.karlinMcGregorModel C).conditionedEndpointMeasure t x) - ∫ u, F u ∂goeMeasure N| ≤
        K * (E.scales C).psiG t := by
  obtain ⟨T₀, K, hK, ht⟩ := E.proposition_4_2 C x hx F B L hB hF hL
  refine ⟨T₀, K, hK, fun t hT => ?_⟩
  obtain ⟨hs, hb⟩ := ht t hT
  refine ⟨E.conditionedEndpointMeasure_probability C t x hs, ?_⟩
  simpa only [KarlinMcGregorModel.conditionedExpectationReal, integral_goeMeasure] using hb

/-- The literal continuous-time inequality (261) for arbitrary particle number. -/
theorem Spatial.proposition_4_2_paper (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.paperStationaryVector C t y)
          ∂(E.karlinMcGregorModel C).conditionedEndpointMeasure t x) -
        ((N.factorial : ℝ) / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
        (∏ i : Fin N, Real.Gamma (3 / 2) / Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2)) *
        ∫ u in realChamber N, F u * vandermonde u * Real.exp (-‖u‖ ^ 2 / 2)| ≤
          K * (E.scales C).psiG t := by
  obtain ⟨T₀, K, hK, ht⟩ := E.proposition_4_2 C x hx F B L hB hF hL
  refine ⟨T₀, K, hK, fun t hT => ?_⟩
  simpa only [KarlinMcGregorModel.conditionedExpectationReal, goeExpectation_eq_paper] using (ht t hT).2

/-- The literal inequality (261) for an arbitrary mixed discrete schedule. -/
theorem Discrete.proposition_4_2_paper (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    ∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (E.paperStationaryVector C t y)
          ∂(E.karlinMcGregorModel C).conditionedEndpointMeasure t x) -
        ((N.factorial : ℝ) / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
        (∏ i : Fin N, Real.Gamma (3 / 2) / Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2)) *
        ∫ u in realChamber N, F u * vandermonde u * Real.exp (-‖u‖ ^ 2 / 2)| ≤
          K * (E.scales C).psiG t := by
  obtain ⟨T₀, K, hK, ht⟩ := E.proposition_4_2 C x hx F B L hB hF hL
  refine ⟨T₀, K, hK, fun t hT => ?_⟩
  simpa only [KarlinMcGregorModel.conditionedExpectationReal, goeExpectation_eq_paper] using (ht t hT).2

end CollisionTail
