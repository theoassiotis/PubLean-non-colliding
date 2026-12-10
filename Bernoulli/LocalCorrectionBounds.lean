module

public import Bernoulli.LocalCorrection

/-! Uniform quadratic correction and linear derivative bounds (101). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex

namespace LocalDescent

theorem coefficient_bound (f : ℂ → ℂ) (u : ℂ) (n : ℕ) (M₁ M₂ V : ℝ)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hV : 0 < V)
    (hb : V / 2 ≤ (iteratedDeriv 2 f u).re)
    (hd : ‖iteratedDeriv (2 * n + 1) f u‖ ≤
      ((2 * n).factorial : ℝ) * M₁ * M₂ ^ (2 * n + 1) * V) :
    (2 * n + 1 : ℕ) * |coefficient f u n / ((2 * n).factorial : ℝ)| ≤
      2 * M₁ * M₂ ^ (2 * n + 1) := by
  have hbpos : 0 < (iteratedDeriv 2 f u).re := by linarith
  have hf : (0 : ℝ) < (2 * n).factorial := by positivity
  have hn : (0 : ℝ) < (2 * n + 1 : ℕ) := by positivity
  have ha : |(-1 : ℝ) ^ (n + 1)| = 1 := by rw [abs_pow]; norm_num
  have heq : (2 * n + 1 : ℕ) * |coefficient f u n / ((2 * n).factorial : ℝ)| =
      |(iteratedDeriv (2 * n + 1) f u).re| /
        (iteratedDeriv 2 f u).re / ((2 * n).factorial : ℝ) := by
    rw [coefficient, abs_div, abs_div, abs_mul, abs_div, ha,
      abs_of_pos hn, abs_of_pos hbpos, abs_of_pos hf]
    field_simp
  rw [heq]
  apply (div_le_iff₀ hf).mpr
  apply (div_le_iff₀ hbpos).mpr
  have hnorm := (Complex.abs_re_le_norm _).trans hd
  have hh := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 2 * M₁ * M₂ ^ (2 * n + 1) * ((2 * n).factorial : ℝ) by positivity)
  nlinarith

/-- A polynomial of degree at least two with the normalized coefficient bound
has the uniform estimates needed for both the curve and its velocity. -/
theorem polynomial_bounds (k : ℕ) (hk : 2 ≤ k) (d M₁ M₂ θ : ℝ)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hd : (k + 1 : ℕ) * |d| ≤ 2 * M₁ * M₂ ^ (k + 1))
    (hθ : |θ| ≤ M₂⁻¹) :
    |d * θ ^ k| ≤ 2 * M₁ * M₂ ^ 3 * |θ| ^ 2 ∧
    |(k : ℝ) * d * θ ^ (k - 1)| ≤ 2 * M₁ * M₂ ^ 3 * |θ| := by
  have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hd₀ : |d| ≤ 2 * M₁ * M₂ ^ (k + 1) := by
    push_cast at hd
    nlinarith [abs_nonneg d]
  have hd₁ : (k : ℝ) * |d| ≤ 2 * M₁ * M₂ ^ (k + 1) := by
    push_cast at hd
    nlinarith [abs_nonneg d]
  have hr : 0 ≤ M₂ * |θ| := mul_nonneg hM₂.le (abs_nonneg θ)
  have hr₁ : M₂ * |θ| ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hθ hM₂.le
    simpa only [mul_inv_cancel₀ hM₂.ne'] using h
  have hp₂ := pow_le_pow_of_le_one hr hr₁ hk
  have hp₁ := pow_le_pow_of_le_one hr hr₁ (show 1 ≤ k - 1 by omega)
  constructor
  · rw [abs_mul, abs_pow]
    calc
      _ ≤ (2 * M₁ * M₂ ^ (k + 1)) * |θ| ^ k :=
        mul_le_mul_of_nonneg_right hd₀ (pow_nonneg (abs_nonneg θ) _)
      _ = 2 * M₁ * M₂ * (M₂ * |θ|) ^ k := by rw [mul_pow, pow_succ]; ring
      _ ≤ 2 * M₁ * M₂ * (M₂ * |θ|) ^ 2 :=
        mul_le_mul_of_nonneg_left hp₂ (by positivity)
      _ = _ := by ring
  · rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hkn]
    calc
      _ ≤ (2 * M₁ * M₂ ^ (k + 1)) * |θ| ^ (k - 1) :=
        mul_le_mul_of_nonneg_right hd₁ (pow_nonneg (abs_nonneg θ) _)
      _ = 2 * M₁ * M₂ ^ 2 * (M₂ * |θ|) ^ (k - 1) := by
        rw [show k + 1 = 2 + (k - 1) by omega, pow_add, mul_pow]
        ring
      _ ≤ 2 * M₁ * M₂ ^ 2 * (M₂ * |θ|) := by
        simpa only [pow_one] using mul_le_mul_of_nonneg_left hp₁
          (show 0 ≤ 2 * M₁ * M₂ ^ 2 by positivity)
      _ = _ := by ring

theorem correction_bounds (f : ℂ → ℂ) (u : ℂ) (M₁ M₂ V : ℝ)
    (hcrit : iteratedDeriv 1 f u = 0) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hV : 0 < V)
    (hb : V / 2 ≤ (iteratedDeriv 2 f u).re)
    (hd : ∀ n : ℕ, ‖iteratedDeriv (2 * n + 1) f u‖ ≤
      ((2 * n).factorial : ℝ) * M₁ * M₂ ^ (2 * n + 1) * V)
    (θ : ℝ) (hθ : |θ| ≤ M₂⁻¹) :
    |correction f u θ| ≤ 2 * M₁ * M₂ ^ 3 * |θ| ^ 2 ∧
    |deriv (correction f u) θ| ≤ 2 * M₁ * M₂ ^ 3 * |θ| := by
  rw [(correction_hasDerivAt f u θ).deriv]
  by_cases h : ∃ n, OddNonzero f u n
  · have hn := oddOrder_pos hcrit h
    simp only [correction, correctionSlope, dite_eq_left h]
    exact polynomial_bounds (2 * Nat.find h) (by omega) _ M₁ M₂ θ hM₁ hM₂
      (coefficient_bound f u (Nat.find h) M₁ M₂ V hM₁ hM₂ hV hb (hd _)) hθ
  · simp only [correction, correctionSlope, dite_eq_right h, abs_zero]
    constructor <;> positivity

end LocalDescent
