module
public import Bernoulli.SaddleTaylor
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Uniform pointwise Gaussian domination and error, requiring only a cubic
phase remainder and no Bell-polynomial or odd-order bound. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set
namespace Saddle

noncomputable def gaussian (b x : ℝ) : ℝ := Real.exp (-b * x ^ 2 / 2)

theorem norm_exp_sub_one (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hd (w : ℂ) (_hw : w ∈ closedBall 0 ‖z‖) :
      HasDerivWithinAt Complex.exp (Complex.exp w) (closedBall 0 ‖z‖) w :=
    (Complex.hasDerivAt_exp w).hasDerivWithinAt
  have hb (w : ℂ) (hw : w ∈ closedBall 0 ‖z‖) : ‖Complex.exp w‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    have hn : ‖w‖ ≤ ‖z‖ := by simpa only [mem_closedBall_iff_norm, sub_zero] using hw
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hn)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (convex_closedBall (0 : ℂ) ‖z‖)
    (mem_closedBall_self (norm_nonneg z))
    (show z ∈ closedBall 0 ‖z‖ by simp)
  simpa only [Complex.exp_zero, sub_zero, mul_comm] using h

theorem gaussian_domination (V : ℂ) (b Q x : ℝ) (hb : 0 ≤ b)
    (hsmall : Q * |x| ≤ 1 / 4)
    (hrem : ‖V + (b : ℂ) * (x : ℂ) ^ 2 / 2‖ ≤ Q * b * |x| ^ 3) :
    ‖Complex.exp V‖ ≤ Real.exp (-b * x ^ 2 / 4) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hh := (Complex.re_le_norm _).trans hrem
  have hre : (V + (b : ℂ) * (x : ℂ) ^ 2 / 2).re = V.re + b * x ^ 2 / 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
    rfl
  rw [hre] at hh
  have hm := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ b * |x| ^ 2 by positivity)
  nlinarith [sq_abs x]

theorem gaussian_error (V : ℂ) (b Q x : ℝ) (hb : 0 ≤ b) (hQ : 0 ≤ Q)
    (hsmall : Q * |x| ≤ 1 / 4)
    (hrem : ‖V + (b : ℂ) * (x : ℂ) ^ 2 / 2‖ ≤ Q * b * |x| ^ 3) :
    ‖Complex.exp V - (gaussian b x : ℂ)‖ ≤
      Q * b * |x| ^ 3 * Real.exp (-b * x ^ 2 / 4) := by
  let R := V + (b : ℂ) * (x : ℂ) ^ 2 / 2
  have hR : ‖R‖ ≤ Q * b * |x| ^ 3 := hrem
  have hneg : Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2 / 2) = (gaussian b x : ℂ) := by
    simp only [gaussian, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have heq : Complex.exp V - (gaussian b x : ℂ) =
      (gaussian b x : ℂ) * (Complex.exp R - 1) := by
    rw [← hneg, mul_sub, mul_one, ← Complex.exp_add]
    have hh : -(b : ℂ) * (x : ℂ) ^ 2 / 2 + R = V := by dsimp [R]; ring
    rw [hh]
  have hexp : gaussian b x * Real.exp ‖R‖ ≤ Real.exp (-b * x ^ 2 / 4) := by
    rw [gaussian, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ b * |x| ^ 2 by positivity)
    nlinarith [sq_abs x]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < gaussian b x from Real.exp_pos _)]
  calc
    _ ≤ gaussian b x * (‖R‖ * Real.exp ‖R‖) :=
      mul_le_mul_of_nonneg_left (norm_exp_sub_one R) (Real.exp_pos _).le
    _ = ‖R‖ * (gaussian b x * Real.exp ‖R‖) := by ring
    _ ≤ (Q * b * |x| ^ 3) * Real.exp (-b * x ^ 2 / 4) :=
      mul_le_mul hR hexp (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)

end Saddle
