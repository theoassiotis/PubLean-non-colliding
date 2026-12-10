module
public import Bernoulli.Theorem113Paper

/-! Conditioning the actual independently killed endpoint law on survival.
Its atoms are the original joint survival/endpoint weights divided by the
survival mass. It is a probability measure whenever that mass is positive. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Set Filter
open scoped Topology NNReal
namespace CollisionTail.KarlinMcGregorModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : KarlinMcGregorModel T)

theorem killedMass_nonneg {N : ℕ} (t : T) (x : Fin N → ℕ) : 0 ≤ M.killedMass t x :=
  tsum_nonneg (M.killed_nonneg t x)

theorem killedDensity_integrable {N : ℕ} (t : T) (x : Fin N → ℕ) :
    Integrable (M.killedDensity t x) (M.toGaussianModel.productLaw t x) := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
  filter_upwards with y
  simpa only [Real.norm_eq_abs, abs_of_nonneg (M.killedDensity_bounds t x y).1] using
    (M.killedDensity_bounds t x y).2

noncomputable def killedEndpointMeasure {N : ℕ} (t : T) (x : Fin N → ℕ) : Measure (Fin N → ℕ) :=
  (M.toGaussianModel.productLaw t x).withDensity (fun y => ENNReal.ofReal (M.killedDensity t x y))

theorem killedEndpointMeasure_univ {N : ℕ} (t : T) (x : Fin N → ℕ) :
    M.killedEndpointMeasure t x univ = ENNReal.ofReal (M.killedMass t x) := by
  rw [killedEndpointMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (M.killedDensity_integrable t x)
      (Filter.Eventually.of_forall fun y => (M.killedDensity_bounds t x y).1)]
  congr 1
  simpa only [killedExpectationReal, mul_one] using
    M.killedExpectationReal_one (fun _ _ => 0) t x

theorem killedEndpointMeasure_singleton {N : ℕ} (t : T) (x y : Fin N → ℕ) :
    M.killedEndpointMeasure t x {y} = ENNReal.ofReal (M.killed t x y) := by
  rw [killedEndpointMeasure, withDensity_apply _ (measurableSet_singleton y), lintegral_singleton]
  have hm : (M.toGaussianModel.productLaw t x) {y} =
      ENNReal.ofReal ((M.toGaussianModel.productLaw t x).real {y}) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hm, ← ENNReal.ofReal_mul (M.killedDensity_bounds t x y).1]
  congr 1
  simpa only [mul_comm] using M.killedDensity_mass t x y

noncomputable def conditionedEndpointMeasure {N : ℕ} (t : T) (x : Fin N → ℕ) : Measure (Fin N → ℕ) :=
  (ENNReal.ofReal (M.killedMass t x))⁻¹ • M.killedEndpointMeasure t x

theorem conditionedEndpointMeasure_probability {N : ℕ} (t : T) (x : Fin N → ℕ)
    (hpos : 0 < M.killedMass t x) : IsProbabilityMeasure (M.conditionedEndpointMeasure t x) := by
  constructor
  rw [conditionedEndpointMeasure, smul_apply, smul_eq_mul, M.killedEndpointMeasure_univ,
    ENNReal.inv_mul_cancel (by simpa using hpos) ENNReal.ofReal_ne_top]

theorem conditionedEndpointMeasure_real_singleton {N : ℕ} (t : T) (x y : Fin N → ℕ) :
    (M.conditionedEndpointMeasure t x).real {y} = M.killed t x y / M.killedMass t x := by
  rw [measureReal_def, conditionedEndpointMeasure, smul_apply, smul_eq_mul,
    M.killedEndpointMeasure_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (M.killedMass_nonneg t x), ENNReal.toReal_ofReal (M.killed_nonneg t x y)]
  ring

noncomputable def conditionedExpectationReal {N : ℕ}
    (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N)) (t : T) (x : Fin N → ℕ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  ∫ y, F (V t y) ∂M.conditionedEndpointMeasure t x

theorem conditionedObservable_integrable {N : ℕ}
    (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N)) (t : T) (x : Fin N → ℕ)
    (hpos : 0 < M.killedMass t x) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (B : ℝ) (hF : ∀ u, ‖F u‖ ≤ B) :
    Integrable (fun y => F (V t y)) (M.conditionedEndpointMeasure t x) := by
  have := M.conditionedEndpointMeasure_probability t x hpos
  exact (integrable_const B).mono' (measurable_of_countable _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => hF (V t y))

theorem conditionedExpectationReal_eq_ratio {N : ℕ}
    (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N)) (t : T) (x : Fin N → ℕ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) :
    M.conditionedExpectationReal V t x F = M.killedExpectationReal V t x F / M.killedMass t x := by
  rw [conditionedExpectationReal, conditionedEndpointMeasure, integral_smul_measure,
    killedEndpointMeasure, integral_withDensity_eq_integral_toReal_smul
      (measurable_of_countable _) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (M.killedMass_nonneg t x),
    ENNReal.toReal_ofReal (M.killedDensity_bounds t x _).1, smul_eq_mul]
  rw [div_eq_mul_inv, mul_comm]
  rfl

theorem conditionedExpectationReal_eq_sum {N : ℕ}
    (V : T → (Fin N → ℕ) → EuclideanSpace ℝ (Fin N)) (t : T) (x : Fin N → ℕ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (B : ℝ) (hF : ∀ u, ‖F u‖ ≤ B) :
    M.conditionedExpectationReal V t x F =
      (∑' y, M.killed t x y * F (V t y)) / M.killedMass t x := by
  rw [M.conditionedExpectationReal_eq_ratio, M.killedExpectationReal_eq_sum V t x F B hF]

end CollisionTail.KarlinMcGregorModel
