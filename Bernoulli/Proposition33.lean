module
public import Bernoulli.ContinuousPathLocalization

/-! Proposition 3.3, including its probability-one formulation, for arbitrary
path realizations of the previously verified transition laws. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory
open scoped Topology NNReal
namespace CollisionTail

theorem probability_one_of_ae {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → Prop) (hp : ∀ᵐ ω ∂μ, p ω) : μ {ω | p ω} = 1 := by
  have he : {ω | p ω} =ᵐ[μ] Set.univ := by
    filter_upwards [hp] with ω hω
    simp only [mem_univ, iff_true]
    exact hω
  rw [measure_congr he, measure_univ]

theorem Discrete.proposition_3_3 {Ω : Type} [MeasurableSpace Ω] (E : Discrete) (C : Cesaro E.rate)
    (x : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℕ)
    (P : HasEndpointLaws μ X (fun n => (Mixed.endpointLaw E.toMixed 0 n x).toMeasure)) :
    μ {ω | ∃ T₀ : ℕ, ∀ n ≥ T₀, (E.scales C).inWindow n (X n ω)} = 1 :=
  probability_one_of_ae μ _ (E.proposition_3_3_ae C x μ X P)

theorem Spatial.proposition_3_3 {Ω : Type} [MeasurableSpace Ω] (E : Spatial) (C : Cesaro E.rate)
    (x : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → ℕ)
    (P : HasEndpointLaws μ X (fun t => PureBirth.law E.toPureBirth t x))
    (J : HasUnitBirthTransitions E μ X) (hmono : ∀ᵐ ω ∂μ, Monotone (fun t => X t ω)) :
    μ {ω | ∃ T₀ : ℝ≥0, ∀ s ≥ T₀, (E.scales C).inWindow s (X s ω)} = 1 :=
  probability_one_of_ae μ _ (E.proposition_3_3_ae C x μ X P J hmono)

end CollisionTail
