module
public import Bernoulli.GaussianCutoffTail
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The normalized Gaussian density and its expectation functional, with
the exact normalization used in equation (190). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

 theorem gaussian_radial_integrable {N : ℕ} (c : ℝ) (hc : 0 < c) :
    Integrable (fun v : EuclideanSpace ℝ (Fin N) => Real.exp (-c * ‖v‖ ^ 2)) := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin N)) (b := (c : ℂ)) hc (0 : ℂ) 0
  convert! hi.norm using 1
  funext v
  simp only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.norm_exp, Complex.ofReal_re]

noncomputable def standardGaussianDensity (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (2 * Real.pi) ^ (-(N : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2)

 theorem standardGaussianDensity_pos (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    0 < standardGaussianDensity N v := by unfold standardGaussianDensity; positivity

 theorem standardGaussianDensity_continuous (N : ℕ) : Continuous (standardGaussianDensity N) := by
  unfold standardGaussianDensity
  fun_prop

 theorem standardGaussianDensity_integrable (N : ℕ) : Integrable (standardGaussianDensity N) := by
  have hi := (gaussian_radial_integrable (N := N) (1 / 2) (by norm_num)).const_mul ((2 * Real.pi) ^ (-(N : ℝ) / 2))
  convert hi using 1
  funext v
  unfold standardGaussianDensity
  congr 2
  ring

 theorem standardGaussianDensity_integral (N : ℕ) : (∫ v, standardGaussianDensity N v) = 1 := by
  unfold standardGaussianDensity
  rw [integral_const_mul]
  have he : (fun v : EuclideanSpace ℝ (Fin N) => Real.exp (-‖v‖ ^ 2 / 2)) =
      (fun v => Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) := by funext v; congr 1; ring
  rw [he, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 2)]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hp : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hp, ← Real.rpow_add hpi]
  have hn : -(N : ℝ) / 2 + (N : ℝ) / 2 = 0 := by ring
  rw [hn, Real.rpow_zero]

noncomputable def standardGaussianMeasure (N : ℕ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  volume.withDensity (fun v => ENNReal.ofReal (standardGaussianDensity N v))

instance standardGaussianMeasure_probability (N : ℕ) : IsProbabilityMeasure (standardGaussianMeasure N) where
  measure_univ := by
    rw [standardGaussianMeasure, withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal (standardGaussianDensity_integrable N)
      (Eventually.of_forall fun v => (standardGaussianDensity_pos N v).le), standardGaussianDensity_integral]
    simp

 theorem integral_standardGaussianMeasure (N : ℕ) (H : EuclideanSpace ℝ (Fin N) → ℂ) :
    (∫ v, H v ∂standardGaussianMeasure N) = gaussianExpectation H := by
  rw [standardGaussianMeasure, integral_withDensity_eq_integral_toReal_smul
    ((standardGaussianDensity_continuous N).measurable.ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (standardGaussianDensity_pos N _).le,
    Complex.real_smul]
  unfold standardGaussianDensity gaussianExpectation
  rw [← integral_const_mul]
  congr 1
  funext v
  push_cast
  ring

end CollisionTail
