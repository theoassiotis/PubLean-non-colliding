module
public import Bernoulli.CollisionConstant

/-! The chamber integral in the collision tail is finite and strictly positive
in every dimension. No formula for the GOE normalization is assumed. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Inhomogeneous Set Filter
open scoped Topology NNReal
namespace CollisionTail

noncomputable def gaussianCollisionConstant (N : ℕ) : ℝ :=
  gaussianChamberExpectationReal (fun _ : EuclideanSpace ℝ (Fin N) => 1)

noncomputable def chamberVandermondeReal {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, max 0 (u j - u i)

theorem chamberVandermondeReal_ofReal {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    (chamberVandermondeReal u : ℂ) = chamberVandermonde u := by
  simp only [chamberVandermondeReal, chamberVandermonde, positiveGap, Complex.ofReal_prod]

theorem chamberVandermondeReal_continuous (N : ℕ) :
    Continuous (chamberVandermondeReal (N := N)) := by
  unfold chamberVandermondeReal
  fun_prop

theorem chamberVandermondeReal_nonneg {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    0 ≤ chamberVandermondeReal u := by
  apply Finset.prod_nonneg
  intro i _
  exact Finset.prod_nonneg (fun j _ => le_max_left _ _)

theorem chamberVandermondeReal_pos {N : ℕ} (u : EuclideanSpace ℝ (Fin N))
    (hu : StrictMono (fun i => u i)) : 0 < chamberVandermondeReal u := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  exact (sub_pos.mpr (hu (Finset.mem_Ioi.mp hj))).trans_le (le_max_right _ _)

theorem chamberVandermondeReal_gaussian_integrable (N : ℕ) :
    Integrable (chamberVandermondeReal (N := N)) (standardGaussianMeasure N) := by
  have hh := (chamberVandermonde_polynomial_test N).gaussianTest.gaussian_integrable.re
  change Integrable (fun u => (chamberVandermonde u).re) (standardGaussianMeasure N) at hh
  simpa only [← chamberVandermondeReal_ofReal, Complex.ofReal_re] using hh

theorem gaussianCollisionConstant_eq_expectation (N : ℕ) :
    gaussianCollisionConstant N =
      ∫ u, chamberVandermondeReal u ∂standardGaussianMeasure N := by
  have hh : (∫ u, chamberVandermonde u ∂standardGaussianMeasure N) =
      (gaussianCollisionConstant N : ℂ) := by
    rw [integral_standardGaussianMeasure]
    calc
      _ = gaussianChamberExpectation (fun _ => 1) := by
        simpa only [Complex.ofReal_one, mul_one] using gaussianExpectation_chamber
          (fun _ : EuclideanSpace ℝ (Fin N) => 1)
      _ = _ := gaussianChamberExpectation_ofReal _
  simp only [← chamberVandermondeReal_ofReal, integral_complex_ofReal] at hh
  exact (Complex.ofReal_injective hh).symm

theorem chamberVandermondeReal_density_integrable (N : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin N) =>
      chamberVandermondeReal u * standardGaussianDensity N u) := by
  have hh := chamberVandermondeReal_gaussian_integrable N
  rw [standardGaussianMeasure, integrable_withDensity_iff
    ((standardGaussianDensity_continuous N).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hh
  simpa only [ENNReal.toReal_ofReal (standardGaussianDensity_pos N _).le] using hh

theorem gaussianCollisionConstant_eq_density_integral (N : ℕ) :
    gaussianCollisionConstant N = ∫ u : EuclideanSpace ℝ (Fin N),
      chamberVandermondeReal u * standardGaussianDensity N u := by
  rw [gaussianCollisionConstant_eq_expectation, standardGaussianMeasure,
    integral_withDensity_eq_integral_toReal_smul
      ((standardGaussianDensity_continuous N).measurable.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (standardGaussianDensity_pos N _).le, smul_eq_mul, mul_comm]

theorem gaussianCollisionConstant_pos (N : ℕ) : 0 < gaussianCollisionConstant N := by
  rw [gaussianCollisionConstant_eq_density_integral]
  apply integral_pos_of_integrable_nonneg_ne_zero
    ((chamberVandermondeReal_continuous N).mul (standardGaussianDensity_continuous N))
    (chamberVandermondeReal_density_integrable N)
    (fun u => mul_nonneg (chamberVandermondeReal_nonneg u) (standardGaussianDensity_pos N u).le)
    (x := (WithLp.toLp 2 (fun i : Fin N => (i.val : ℝ))))
  apply ne_of_gt
  apply mul_pos _ (standardGaussianDensity_pos N _)
  apply chamberVandermondeReal_pos
  intro i j hij
  change (i.val : ℝ) < (j.val : ℝ)
  exact_mod_cast hij

theorem gaussianCollisionConstant_zero : gaussianCollisionConstant 0 = 1 := by
  rw [gaussianCollisionConstant_eq_expectation]
  simp [chamberVandermondeReal]

theorem gaussianCollisionConstant_one : gaussianCollisionConstant 1 = 1 := by
  rw [gaussianCollisionConstant_eq_expectation]
  have he : chamberVandermondeReal (N := 1) = fun _ => 1 := by
    funext u
    simp [chamberVandermondeReal]
  rw [he]
  simp

/-- An exact reduction of arbitrary-dimensional normalization
to its two-step integral recurrence, using the two base cases. -/
theorem gaussianCollisionConstant_eq_iff_add_two :
    (∀ N, gaussianCollisionConstant N = collisionConstant N) ↔
    (∀ N, gaussianCollisionConstant (N + 2) = gaussianCollisionConstant N *
      ((N.factorial : ℝ) / (2 ^ N * Real.sqrt Real.pi))) := by
  constructor
  · intro hN N
    rw [hN (N + 2), hN N, collisionConstant_add_two]
  · exact collisionConstant_unique gaussianCollisionConstant gaussianCollisionConstant_zero
      gaussianCollisionConstant_one

end CollisionTail
