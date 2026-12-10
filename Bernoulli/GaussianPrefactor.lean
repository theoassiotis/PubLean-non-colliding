module
public import Bernoulli.GaussianPointwise

/-! Polynomial prefactor error (127), with an explicit degree-dependent
constant and no restriction on the first nonzero odd derivative. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric
namespace Saddle

noncomputable def polyErrorConstant (K : ℝ) (n : ℕ) : ℝ := K * (n + 1 : ℕ) * (1 + K) ^ n

theorem power_error (z w : ℂ) (x K : ℝ) (hx : 0 ≤ x) (hK : 0 ≤ K)
    (hz : ‖z‖ ≤ (1 + K) * x) (hw : ‖w‖ ≤ x) (hd : ‖z - w‖ ≤ K * x ^ 2) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * K * (1 + K) ^ n * x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : z ^ (n + 1) - w ^ (n + 1) = z * (z ^ n - w ^ n) + (z - w) * w ^ n := by ring
    rw [heq]
    have hmain : ‖z * (z ^ n - w ^ n) + (z - w) * w ^ n‖ ≤
        ((1 + K) * x) * ((n : ℝ) * K * (1 + K) ^ n * x ^ (n + 1)) +
          (K * x ^ 2) * x ^ n := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow]
      exact add_le_add (mul_le_mul hz ih (norm_nonneg _) (by positivity))
        (mul_le_mul hd (pow_le_pow_left₀ (norm_nonneg w) hw n) (by positivity) (by positivity))
    have hp : 1 ≤ (1 + K) ^ (n + 1) := one_le_pow₀ (by linarith)
    have hcoeff := mul_le_mul_of_nonneg_left hp (show 0 ≤ K * x ^ (n + 2) by positivity)
    simp only [pow_succ] at hmain hcoeff ⊢
    push_cast
    nlinarith

theorem prefactor_error (f : ℂ → ℂ) (u x K : ℝ) (hK : 0 ≤ K) (hx : |x| ≤ 1)
    (hχ : |LocalDescent.correction f (u : ℂ) x| ≤ K * |x| ^ 2)
    (hχ₁ : |LocalDescent.correctionSlope f (u : ℂ) x| ≤ K * |x|) (n : ℕ) :
    ‖(LocalDescent.curve f u x - (u : ℂ)) ^ n * LocalDescent.velocity f u x -
        I ^ (n + 1) * (x : ℂ) ^ n‖ ≤ polyErrorConstant K n * |x| ^ (n + 1) := by
  let z := LocalDescent.curve f u x - (u : ℂ)
  let w := I * (x : ℂ)
  have hz : ‖z‖ ≤ (1 + K) * |x| := LocalDescent.curve_distance f u x K hK hx hχ
  have hw : ‖w‖ ≤ |x| := by simp [w, Complex.norm_real, Real.norm_eq_abs]
  have hd : ‖z - w‖ ≤ K * |x| ^ 2 := by
    have heq : z - w = (LocalDescent.correction f (u : ℂ) x : ℂ) := by dsimp [z, w, LocalDescent.curve]; ring
    simpa only [heq, Complex.norm_real, Real.norm_eq_abs] using hχ
  have hp := power_error z w |x| K (abs_nonneg x) hK hz hw hd n
  have hv : ‖LocalDescent.velocity f u x - I‖ ≤ K * |x| := by
    simpa only [LocalDescent.velocity, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hχ₁
  have heq : z ^ n * LocalDescent.velocity f u x - I ^ (n + 1) * (x : ℂ) ^ n =
      z ^ n * (LocalDescent.velocity f u x - I) + (z ^ n - w ^ n) * I := by
    dsimp [w]
    rw [mul_pow]
    ring
  rw [heq]
  have hn := norm_add_le (z ^ n * (LocalDescent.velocity f u x - I)) ((z ^ n - w ^ n) * I)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, mul_one] at hn
  have hh := mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz n) hv (norm_nonneg _) (by positivity)
  dsimp [polyErrorConstant]
  rw [mul_pow] at hh
  simp only [pow_succ] at hp ⊢
  push_cast
  nlinarith

/-- Pointwise error against the Gaussian monomial, integrable with the exact
extra half-power after rescaling. -/
theorem integrand_error (f : ℂ → ℂ) (u x K b Q : ℝ) (V : ℂ)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (hQ : 0 ≤ Q) (hx : |x| ≤ 1)
    (hχ : |LocalDescent.correction f (u : ℂ) x| ≤ K * |x| ^ 2)
    (hχ₁ : |LocalDescent.correctionSlope f (u : ℂ) x| ≤ K * |x|)
    (hsmall : Q * |x| ≤ 1 / 4)
    (hrem : ‖V + (b : ℂ) * (x : ℂ) ^ 2 / 2‖ ≤ Q * b * |x| ^ 3) (n : ℕ) :
    ‖(LocalDescent.curve f u x - (u : ℂ)) ^ n * LocalDescent.velocity f u x * Complex.exp V -
        I ^ (n + 1) * (x : ℂ) ^ n * (gaussian b x : ℂ)‖ ≤
      (polyErrorConstant K n * |x| ^ (n + 1) + Q * b * |x| ^ (n + 3)) * Real.exp (-b * x ^ 2 / 4) := by
  let p := (LocalDescent.curve f u x - (u : ℂ)) ^ n * LocalDescent.velocity f u x
  let q := I ^ (n + 1) * (x : ℂ) ^ n
  have hq : ‖q‖ = |x| ^ n := by simp [q, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hp := prefactor_error f u x K hK hx hχ hχ₁ n
  have he := gaussian_error V b Q x hb hQ hsmall hrem
  have hd := gaussian_domination V b Q x hb hsmall hrem
  have heq : p * Complex.exp V - q * (gaussian b x : ℂ) =
      (p - q) * Complex.exp V + q * (Complex.exp V - (gaussian b x : ℂ)) := by ring
  change ‖p * Complex.exp V - q * (gaussian b x : ℂ)‖ ≤ _
  rw [heq]
  have hh := norm_add_le ((p - q) * Complex.exp V) (q * (Complex.exp V - (gaussian b x : ℂ)))
  rw [norm_mul, norm_mul, hq] at hh
  have h₁ := mul_le_mul hp hd (norm_nonneg _) (show 0 ≤ polyErrorConstant K n * |x| ^ (n + 1) by
    dsimp [polyErrorConstant]; positivity)
  have h₂ := mul_le_mul_of_nonneg_left he (pow_nonneg (abs_nonneg x) n)
  calc
    _ ≤ polyErrorConstant K n * |x| ^ (n + 1) * Real.exp (-b * x ^ 2 / 4) +
        |x| ^ n * (Q * b * |x| ^ 3 * Real.exp (-b * x ^ 2 / 4)) :=
      hh.trans (add_le_add h₁ h₂)
    _ = _ := by rw [pow_add |x| n 3]; ring

end Saddle
