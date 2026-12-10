module

public import Bernoulli.LocalCorrectionBounds
public import Bernoulli.DescentCurve
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! A uniform local descent criterion proved by two mean-value estimates. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Filter Set
open scoped Topology ContDiff

namespace LocalDescent

/-- A bounded third derivative gives a quadratic remainder for the first
 derivative, on a disk about any stationary point. -/
theorem first_remainder (g g₁ g₂ : ℂ → ℂ) (D : Set ℂ) (u z : ℂ) (H : ℝ)
    (hH : 0 ≤ H) (hD : closedBall u ‖z - u‖ ⊆ D)
    (hd : ∀ w ∈ D, HasDerivAt g (g₁ w) w)
    (hd₁ : ∀ w ∈ D, HasDerivAt g₁ (g₂ w) w)
    (hb : ∀ w ∈ D, ‖g₂ w‖ ≤ H) (hzero : g u = 0) :
    ‖g z - g₁ u * (z - u)‖ ≤ H * ‖z - u‖ ^ 2 := by
  let K := closedBall u ‖z - u‖
  have hu : u ∈ K := mem_closedBall_self (norm_nonneg _)
  have hz : z ∈ K := by simp only [K, mem_closedBall, dist_eq_norm, le_refl]
  have hv (w : ℂ) (hw : w ∈ K) : ‖g₁ w - g₁ u‖ ≤ H * ‖w - u‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hd₁ x (hD hx)).hasDerivWithinAt) (fun x hx => hb x (hD hx))
      (convex_closedBall u _) hu hw
  have he (w : ℂ) (hw : w ∈ K) :
      HasDerivWithinAt (fun x => g x - g₁ u * (x - u)) (g₁ w - g₁ u) K w := by
    convert! ((hd w (hD hw)).sub
      (((hasDerivAt_id w).sub_const u).const_mul (g₁ u))).hasDerivWithinAt using 1
    ring
  have hbound (w : ℂ) (hw : w ∈ K) : ‖g₁ w - g₁ u‖ ≤ H * ‖z - u‖ :=
    (hv w hw).trans (mul_le_mul_of_nonneg_left
      (by simpa only [K, mem_closedBall, dist_eq_norm] using hw) hH)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le he hbound
    (convex_closedBall u _) hu hz
  simpa only [hzero, sub_self, mul_zero, sub_zero, mul_assoc, ← pow_two] using h

/-- The phase derivative along the exact correction curve. -/
theorem height_hasDerivAt (f g : ℂ → ℂ) (u θ : ℝ)
    (hd : HasDerivAt f (g (curve f u θ)) (curve f u θ)) :
    HasDerivAt (Descent.height f (curve f u))
      (g (curve f u θ) * velocity f u θ).re θ := by
  have h := hd.comp θ (curve_hasDerivAt f u θ)
  convert! Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ h using 1

/-- A quadratic bound on the correction and a linear bound on its derivative
 give a uniform error bound in the real-phase derivative. -/
theorem height_error (f g g₁ g₂ : ℂ → ℂ) (u θ K H b : ℝ) (D : Set ℂ)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hb : 0 ≤ b) (hθ : |θ| ≤ 1)
    (hχ : |correction f (u : ℂ) θ| ≤ K * |θ| ^ 2)
    (hχ₁ : |correctionSlope f (u : ℂ) θ| ≤ K * |θ|)
    (hD : closedBall (u : ℂ) ‖curve f u θ - (u : ℂ)‖ ⊆ D)
    (hd : ∀ w ∈ D, HasDerivAt g (g₁ w) w)
    (hd₁ : ∀ w ∈ D, HasDerivAt g₁ (g₂ w) w)
    (hbound : ∀ w ∈ D, ‖g₂ w‖ ≤ H)
    (hzero : g (u : ℂ) = 0) (hcurv : g₁ (u : ℂ) = (b : ℂ)) :
    |(g (curve f u θ) * velocity f u θ).re + b * θ| ≤
      (H * (1 + K) ^ 3 + b * K ^ 2) * |θ| ^ 2 := by
  let z := curve f u θ
  let v := velocity f u θ
  have hzn : ‖z - (u : ℂ)‖ ≤ (1 + K) * |θ| := by
    have heq : z - (u : ℂ) = I * (θ : ℂ) + (correction f (u : ℂ) θ : ℂ) := by
      dsimp [z, curve]; ring
    rw [heq]
    have h := norm_add_le (I * (θ : ℂ)) (correction f (u : ℂ) θ : ℂ)
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
    have hs : |θ| ^ 2 ≤ |θ| := by nlinarith [abs_nonneg θ]
    nlinarith [mul_le_mul_of_nonneg_left hs hK]
  have hvn : ‖v‖ ≤ 1 + K := by
    have h := norm_add_le I (correctionSlope f (u : ℂ) θ : ℂ)
    simp only [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] at h
    dsimp [v, velocity]
    nlinarith
  have hrem := first_remainder g g₁ g₂ D (u : ℂ) z H hH hD hd hd₁ hbound hzero
  rw [hcurv] at hrem
  have herr : |((g z - (b : ℂ) * (z - (u : ℂ))) * v).re| ≤
      H * (1 + K) ^ 3 * |θ| ^ 2 := by
    calc
      _ ≤ ‖(g z - (b : ℂ) * (z - (u : ℂ))) * v‖ := Complex.abs_re_le_norm _
      _ = ‖g z - (b : ℂ) * (z - (u : ℂ))‖ * ‖v‖ := norm_mul _ _
      _ ≤ (H * ((1 + K) * |θ|) ^ 2) * (1 + K) :=
        mul_le_mul (hrem.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hzn 2) hH)) hvn (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hquad : |b * correction f (u : ℂ) θ * correctionSlope f (u : ℂ) θ| ≤
      b * K ^ 2 * |θ| ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hb]
    have hp := mul_le_mul hχ hχ₁ (abs_nonneg _) (by positivity : 0 ≤ K * |θ| ^ 2)
    have hs : |θ| ^ 3 ≤ |θ| ^ 2 := pow_le_pow_of_le_one (abs_nonneg θ) hθ (by omega)
    nlinarith [mul_le_mul_of_nonneg_left hp hb,
      mul_le_mul_of_nonneg_left hs (show 0 ≤ b * K ^ 2 by positivity)]
  have heq : (g z * v).re + b * θ =
      ((g z - (b : ℂ) * (z - (u : ℂ))) * v).re +
        b * correction f (u : ℂ) θ * correctionSlope f (u : ℂ) θ := by
    dsimp [z, v, curve, velocity]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (by nlinarith)

end LocalDescent
