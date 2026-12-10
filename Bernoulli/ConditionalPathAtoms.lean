module
public import Bernoulli.ConditionedEndpointLaw
public import Mathlib.Probability.ConditionalProbability

/-! The conditional endpoint atoms are the original joint event probabilities
divided by the original survival probabilities, in both concrete path models. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Set
open scoped NNReal
namespace CollisionTail

namespace KarlinMcGregorModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : KarlinMcGregorModel T)

/-- The atom characterization identifies the law with ordinary conditioning
on any path realization carrying the same survival and joint endpoint events. -/
theorem conditionedEndpointMeasure_eq_cond_map {N : ℕ} (t : T) (x : Fin N → ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin N → ℕ) (S : Set Ω)
    (hX : Measurable X) (hS : μ S = ENNReal.ofReal (M.killedMass t x))
    (hjoint : ∀ y, μ (S ∩ X ⁻¹' {y}) = ENNReal.ofReal (M.killed t x y)) :
    M.conditionedEndpointMeasure t x = (ProbabilityTheory.cond μ S).map X := by
  apply Measure.ext_of_singleton
  intro y
  rw [conditionedEndpointMeasure, smul_apply, smul_eq_mul, M.killedEndpointMeasure_singleton,
    Measure.map_apply hX (measurableSet_singleton y),
    ProbabilityTheory.cond_apply' (hX (measurableSet_singleton y)) μ, hS, hjoint]

theorem conditionedExpectationReal_eq_cond_integral {N : ℕ}
    (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N)) (t : T) (x : Fin N → ℕ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Fin N → ℕ) (S : Set Ω)
    (hX : Measurable X) (hS : μ S = ENNReal.ofReal (M.killedMass t x))
    (hjoint : ∀ y, μ (S ∩ X ⁻¹' {y}) = ENNReal.ofReal (M.killed t x y)) :
    M.conditionedExpectationReal V t x F =
      ∫ ω, F (V t (X ω)) ∂ProbabilityTheory.cond μ S := by
  rw [conditionedExpectationReal, M.conditionedEndpointMeasure_eq_cond_map t x μ X S hX hS hjoint,
    integral_map hX.aemeasurable (measurable_of_countable _).aestronglyMeasurable]

end KarlinMcGregorModel

theorem Spatial.conditionedEndpointMeasure_atom (E : Spatial) (C : Cesaro E.rate)
    {N : ℕ} (t : ℝ≥0) (x y : Fin N → ℕ) :
    ((E.karlinMcGregorModel C).conditionedEndpointMeasure t x).real {y} =
      (PureBirth.killedLaw E.toPureBirth t x y).real {true} /
        (PureBirth.survivalLaw E.toPureBirth t x).real {true} := by
  rw [KarlinMcGregorModel.conditionedEndpointMeasure_real_singleton, E.killedMass_eq_survival C]
  rfl

theorem Discrete.conditionedEndpointMeasure_atom (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (t : ℕ) (x y : Fin N → ℕ) :
    ((E.karlinMcGregorModel C).conditionedEndpointMeasure t x).real {y} =
      (Mixed.killedEventLaw E.toMixed 0 t x y).toMeasure.real {true} /
        (Mixed.survivalLaw E.toMixed 0 t x).toMeasure.real {true} := by
  rw [KarlinMcGregorModel.conditionedEndpointMeasure_real_singleton, E.killedMass_eq_survival C]
  change Mixed.killed E.toMixed 0 t x y / _ = _
  congr 1
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
    Mixed.killedEventLaw_true, ENNReal.toReal_ofReal (Mixed.killed_nonneg E.toMixed 0 t x y)]

theorem Spatial.conditionedEndpointMeasure_probability (E : Spatial) (C : Cesaro E.rate)
    {N : ℕ} (t : ℝ≥0) (x : Fin N → ℕ)
    (hs : 0 < PureBirth.survivalProbability E.toPureBirth t x) :
    IsProbabilityMeasure ((E.karlinMcGregorModel C).conditionedEndpointMeasure t x) := by
  apply KarlinMcGregorModel.conditionedEndpointMeasure_probability
  rwa [E.killedMass_eq_survival C]

theorem Discrete.conditionedEndpointMeasure_probability (E : Discrete) (C : Cesaro E.rate)
    {N : ℕ} (t : ℕ) (x : Fin N → ℕ)
    (hs : 0 < Mixed.survivalProbability E.toMixed 0 t x) :
    IsProbabilityMeasure ((E.karlinMcGregorModel C).conditionedEndpointMeasure t x) := by
  apply KarlinMcGregorModel.conditionedEndpointMeasure_probability
  rwa [E.killedMass_eq_survival C]

end CollisionTail
