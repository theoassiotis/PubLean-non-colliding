module
public import Bernoulli.Theorem113Paper

/-! The normalized ordered GOE eigenvalue density of Definition 1.19.
Its normalization is proved from the arbitrary-dimensional chamber integral. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Set Filter
open scoped Topology NNReal
namespace CollisionTail

theorem gaussianChamberExpectationReal_eq_expectation {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → ℝ) :
    gaussianChamberExpectationReal F =
      ∫ u, chamberVandermondeReal u * F u ∂standardGaussianMeasure N := by
  have hh := integral_standardGaussianMeasure N (fun u => chamberVandermonde u * (F u : ℂ))
  rw [gaussianExpectation_chamber, gaussianChamberExpectation_ofReal] at hh
  simp only [← chamberVandermondeReal_ofReal, ← Complex.ofReal_mul, integral_complex_ofReal] at hh
  exact (Complex.ofReal_injective hh).symm

noncomputable def goeExpectation {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  gaussianChamberExpectationReal F / collisionConstant N

noncomputable def goeDensity (N : ℕ) (u : EuclideanSpace ℝ (Fin N)) : ℝ :=
  chamberVandermondeReal u / collisionConstant N

theorem goeDensity_nonneg (N : ℕ) (u : EuclideanSpace ℝ (Fin N)) : 0 ≤ goeDensity N u :=
  div_nonneg (chamberVandermondeReal_nonneg u) (collisionConstant_pos N).le

theorem goeDensity_continuous (N : ℕ) : Continuous (goeDensity N) :=
  (chamberVandermondeReal_continuous N).div_const _

theorem goeDensity_integrable (N : ℕ) : Integrable (goeDensity N) (standardGaussianMeasure N) :=
  (chamberVandermondeReal_gaussian_integrable N).div_const _

theorem goeDensity_integral (N : ℕ) : (∫ u, goeDensity N u ∂standardGaussianMeasure N) = 1 := by
  unfold goeDensity
  rw [integral_div, ← gaussianCollisionConstant_eq_expectation,
    gaussianCollisionConstant_eq_collisionConstant, div_self (collisionConstant_pos N).ne']

noncomputable def goeMeasure (N : ℕ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  (standardGaussianMeasure N).withDensity (fun u => ENNReal.ofReal (goeDensity N u))

instance goeMeasure_probability (N : ℕ) : IsProbabilityMeasure (goeMeasure N) where
  measure_univ := by
    rw [goeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (goeDensity_integrable N)
        (Filter.Eventually.of_forall (goeDensity_nonneg N)), goeDensity_integral]
    simp

theorem goeObservable_integrable {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (hcont : Continuous F) (B : ℝ) (hF : ∀ u, ‖F u‖ ≤ B) : Integrable F (goeMeasure N) :=
  (integrable_const B).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hF)

theorem integral_goeMeasure {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ) :
    (∫ u, F u ∂goeMeasure N) = goeExpectation F := by
  rw [goeMeasure, integral_withDensity_eq_integral_toReal_smul
    ((goeDensity_continuous N).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  simp_rw [ENNReal.toReal_ofReal (goeDensity_nonneg N _)]
  unfold goeDensity
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div, goeExpectation, gaussianChamberExpectationReal_eq_expectation]

theorem collisionConstant_inv (N : ℕ) :
    (collisionConstant N)⁻¹ = (N.factorial : ℝ) * ∏ i : Fin N,
      Real.Gamma (3 / 2) / Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2) := by
  simp only [collisionConstant, mul_inv, inv_inv]
  rw [← Finset.prod_inv_distrib]
  simp only [inv_div]

/-- The literal normalization factor and integral in equation (261). -/
theorem goeExpectation_eq_paper {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ) :
    goeExpectation F =
      ((N.factorial : ℝ) / (2 * Real.pi) ^ ((N : ℝ) / 2)) *
      (∏ i : Fin N, Real.Gamma (3 / 2) / Real.Gamma (1 + ((i.val + 1 : ℕ) : ℝ) / 2)) *
      ∫ u in realChamber N, F u * vandermonde u * Real.exp (-‖u‖ ^ 2 / 2) := by
  rw [goeExpectation, div_eq_mul_inv, collisionConstant_inv, gaussianChamberExpectationReal,
    show -(N : ℝ) / 2 = -((N : ℝ) / 2) by ring,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  ring

theorem goeExpectation_one (N : ℕ) :
    goeExpectation (fun _ : EuclideanSpace ℝ (Fin N) => 1) = 1 := by
  rw [← integral_goeMeasure]
  simp

end CollisionTail
