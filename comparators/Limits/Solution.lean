import Bernoulli.ConditionedEndpointLaw
import Bernoulli.StationaryEventualUniqueness
import Bernoulli.Theorem120Paper
import Bernoulli.Corollary121Paper

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set Inhomogeneous
open scoped Topology NNReal ENNReal
namespace CollisionTail

namespace PaperCheck

/-- Inclusive reciprocal sum with the same rounded centre and fluctuation scale. -/
noncomputable def reciprocalCoordinate {T : Type} {N : ℕ} (S : ScaleData T)
    (t : T) (y : Fin N → ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i =>
    ((∑ k ∈ Finset.range (y i + 1), (S.spatial.rate k)⁻¹) - S.cesaro.Λ * S.centre t) / S.sigma t)

theorem spatialStationaryLimits {Ω : Type} [MeasurableSpace Ω]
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

theorem discreteStationaryLimits {Ω : Type} [MeasurableSpace Ω]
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

theorem spatialReciprocalLimits (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    (∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (reciprocalCoordinate (E.scales C) t y) ∂(E.gaussianModel C).productLaw t x) -
        (1 / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
          ∫ u, F u * Real.exp (-‖u‖ ^ 2 / 2)| ≤ K * (E.scales C).psiG t) ∧
    (∃ T₀ : ℝ≥0, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (reciprocalCoordinate (E.scales C) t y)
          ∂(E.karlinMcGregorModel C).conditionedEndpointMeasure t x) -
        ((N.factorial : ℝ) / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
        (∏ i : Fin N, Real.Gamma (3 / 2) / Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2)) *
        ∫ u in realChamber N, F u * vandermonde u * Real.exp (-‖u‖ ^ 2 / 2)| ≤
          K * (E.scales C).psiG t) := by
  simpa only [reciprocalCoordinate, Spatial.reciprocalVector, CollisionTail.reciprocalVector,
    CollisionTail.reciprocalShift, PrefixBounds.sum] using
    (@Spatial.corollary_1_21_paper E C N x hx F B L hB hF hL)

theorem discreteReciprocalLimits (E : Discrete) (C : Cesaro E.rate) {N : ℕ}
    (x : Fin N → ℕ) (hx : StrictMono x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (L : ℝ≥0) (hB : 0 ≤ B) (hF : ∀ u, ‖F u‖ ≤ B) (hL : LipschitzWith L F) :
    (∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (reciprocalCoordinate (E.scales C) t y) ∂(E.gaussianModel C).productLaw t x) -
        (1 / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
          ∫ u, F u * Real.exp (-‖u‖ ^ 2 / 2)| ≤ K * (E.scales C).psiG t) ∧
    (∃ T₀ : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ t > T₀,
      |(∫ y, F (reciprocalCoordinate (E.scales C) t y)
          ∂(E.karlinMcGregorModel C).conditionedEndpointMeasure t x) -
        ((N.factorial : ℝ) / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
        (∏ i : Fin N, Real.Gamma (3 / 2) / Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2)) *
        ∫ u in realChamber N, F u * vandermonde u * Real.exp (-‖u‖ ^ 2 / 2)| ≤
          K * (E.scales C).psiG t) := by
  simpa only [reciprocalCoordinate, Discrete.reciprocalVector, CollisionTail.reciprocalVector,
    CollisionTail.reciprocalShift, PrefixBounds.sum] using
    (@Discrete.corollary_1_21_paper E C N x hx F B L hB hF hL)

end PaperCheck
end CollisionTail
