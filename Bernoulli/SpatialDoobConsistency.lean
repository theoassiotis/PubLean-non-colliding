module

public import Bernoulli.SpatialCorollary114

/-! Consistency of continuous finite-time Doob laws. Bounded-functional
convergence justifies passage to arbitrary measurable events. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Inhomogeneous MeasureTheory Set Filter
open scoped Topology NNReal

namespace CollisionTail

theorem probabilityMeasure_eq_of_bounded_integrals {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ F : Ω → ℝ, Measurable F → ∀ B : ℝ, (∀ ω, |F ω| ≤ B) →
      (∫ ω, F ω ∂μ) = ∫ ω, F ω ∂ν) : μ = ν := by
  apply Measure.ext
  intro A hA
  have hb (ω : Ω) : |A.indicator (fun _ => (1 : ℝ)) ω| ≤ 1 := by
    by_cases hω : ω ∈ A <;> simp [hω]
  have he := h (A.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hA) 1 hb
  have hr : μ.real A = ν.real A := by
    simpa only [integral_indicator hA, integral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using he
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A), ← ENNReal.ofReal_toReal (measure_ne_top ν A)]
  exact congrArg ENNReal.ofReal hr

/-- Restricting the later finite-time Doob law gives the earlier law whenever
both describe restrictions of the same original full paths and collision time.
The coherence assumptions concern only the original process. -/
theorem Spatial.doobMeasure_consistent (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (r T : ℝ≥0) (x : Fin N → ℕ) (hx : StrictMono x) {Ω₁ Ω₂ Ξ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ξ]
    (P₁ : E.ConditioningRealization r x Ω₁ Ξ) (P₂ : E.ConditioningRealization T x Ω₂ Ξ)
    (R : Ω₂ → Ω₁) (hR : Measurable R) (hfull : P₂.fullLaw = P₁.fullLaw)
    (hfuture : ∀ᶠ s in atTop, P₂.futureSurvives s = P₁.futureSurvives s)
    (hprojection : R ∘ P₂.projection = P₁.projection) :
    P₂.toPathRealization.doobMeasure.map R = P₁.toPathRealization.doobMeasure := by
  let := P₁.toPathRealization.doobMeasure_probability hx
  let := P₂.toPathRealization.doobMeasure_probability hx
  apply probabilityMeasure_eq_of_bounded_integrals
  intro F hFm B hF
  have hl₁ := P₁.conditionedLaw_integral_tendsto C hx F hFm B hF
  have hl₂ := P₂.conditionedLaw_integral_tendsto C hx (F ∘ R) (hFm.comp hR) B (fun ω => hF (R ω))
  have hm : ∀ᶠ s in atTop, (P₂.conditionedLaw s).map R = P₁.conditionedLaw s := by
    filter_upwards [hfuture] with s hs
    rw [Spatial.ConditioningRealization.conditionedLaw, Spatial.ConditioningRealization.conditionedLaw,
      Measure.map_map hR P₂.projection_measurable, hprojection, hfull, hs]
  have he : ∀ᶠ s in atTop, (∫ ω, F ω ∂P₁.conditionedLaw s) =
      ∫ ω, (F ∘ R) ω ∂P₂.conditionedLaw s := by
    filter_upwards [hm] with s hs
    rw [← hs, integral_map hR.aemeasurable hFm.aestronglyMeasurable]
    rfl
  have hu := tendsto_nhds_unique hl₂ (hl₁.congr' he)
  rw [integral_map hR.aemeasurable hFm.aestronglyMeasurable]
  exact hu

end CollisionTail
