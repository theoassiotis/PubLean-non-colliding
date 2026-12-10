module
public import Bernoulli.MomentNormalization

/-! Exact Gaussian moment ratios and elementary quotient bounds. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set
namespace Saddle

theorem gaussianLocalMoment_even_factor (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ)
    (u b : ℝ) (hb : 0 < b) (k : ℕ) :
    gaussianLocalMoment rate m f u b (2 * k) =
      ((-1 : ℂ) ^ k * ((2 * k - 1).doubleFactorial : ℂ) * (b ^ (-(k : ℝ)) : ℝ)) *
        gaussianLocalMoment rate m f u b 0 := by
  rw [gaussianLocalMoment, gaussianMoment_even k b hb, gaussianLocalMoment_zero rate m f u b hb]
  have hp : b ^ (-((2 * k : ℕ) + 1 : ℝ) / 2) = b ^ (-(k : ℝ)) * b ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hb]
    congr 1
    push_cast
    ring
  rw [hp]
  push_cast
  field_simp

theorem gaussianLocalMoment_odd_eq_zero (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ)
    (u b : ℝ) (n : ℕ) (hn : Odd n) : gaussianLocalMoment rate m f u b n = 0 := by
  rw [gaussianLocalMoment, gaussianMoment_odd n hn b, mul_zero]

theorem ratio_error_relative (J P L A : ℂ) (ε ε₀ : ℝ)
    (hL : 0 < ‖L‖) (hp : ‖L‖ / 2 ≤ ‖P‖)
    (he : ‖J - A * L‖ ≤ ε * ‖L‖) (he₀ : ‖P - L‖ ≤ ε₀ * ‖L‖) :
    ‖J / P - A‖ ≤ 2 * (ε + ‖A‖ * ε₀) := by
  have hP : 0 < ‖P‖ := by linarith
  have hε : 0 ≤ ε := by nlinarith [norm_nonneg (J - A * L)]
  have hε₀ : 0 ≤ ε₀ := by nlinarith [norm_nonneg (P - L)]
  have hA : 0 ≤ ε + ‖A‖ * ε₀ := by positivity
  have hh := ratio_error J P L A (norm_pos_iff.mp hP)
  apply hh.trans
  apply (div_le_iff₀ hP).mpr
  have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * (ε + ‖A‖ * ε₀) by positivity)
  have hnum := add_le_add he (mul_le_mul_of_nonneg_left he₀ (norm_nonneg A))
  nlinarith

end Saddle
