import Bernoulli.DiscreteConditioning
import Bernoulli.SpatialConditioning
import Bernoulli.DiscreteCorollary114
import Bernoulli.SpatialCorollary114

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open MeasureTheory Filter Set Inhomogeneous
open scoped Topology NNReal ENNReal
namespace CollisionTail

namespace PaperCheck

theorem discreteDoobLimit (E : Discrete) (C : Cesaro E.rate)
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

theorem spatialDoobLimit (E : Spatial) (C : Cesaro E.rate) {N : ℕ}
    (T : ℝ≥0) (x : Fin N → ℕ) (hx : StrictMono x) {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : E.ConditioningRealization T x Ω Ξ)
    (F : Ω → ℝ) (hFm : Measurable F) (B : ℝ) (hF : ∀ ω, |F ω| ≤ B) :
    IsProbabilityMeasure P.toPathRealization.doobMeasure ∧
    (∫ ω, F ω ∂P.toPathRealization.doobMeasure) =
      (∫ ω, if ω ∈ P.survives then (h E.rate (P.endpoint ω) / h E.rate x) * F ω else 0 ∂P.law) ∧
    Tendsto (fun s => ∫ ω, F ω ∂P.conditionedLaw s) atTop
      (𝓝 (∫ ω, F ω ∂P.toPathRealization.doobMeasure)) := by
  apply @Spatial.corollary_1_14_paper <;> assumption

end PaperCheck
end CollisionTail
