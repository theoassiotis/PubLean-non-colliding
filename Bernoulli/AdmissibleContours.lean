module

public import Bernoulli.AsymptoticEnvironment
public import Bernoulli.MixedContour
public import Bernoulli.PureBirthContour

/-! The explicit admissible circles (16) and the branch-free form of Proposition 2.1. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Inhomogeneous
open scoped NNReal

namespace CollisionTail

noncomputable def Bounds.contourLeft (b : Bounds) (μ : ℝ) : ℝ :=
  (1 - μ) * b.L - μ * b.U⁻¹

noncomputable def Bounds.contourRight (b : Bounds) (μ : ℝ) : ℝ :=
  (1 - μ) * b.B₁ + μ * b.B₂

noncomputable def Bounds.contourCenter (b : Bounds) (μ : ℝ) : ℝ :=
  (b.contourRight μ + b.contourLeft μ) / 2

noncomputable def Bounds.contourRadius (b : Bounds) (μ : ℝ) : ℝ :=
  (b.contourRight μ - b.contourLeft μ) / 2

/-- The center is exactly the expression in equation (16). -/
theorem Bounds.contourCenter_paper (b : Bounds) (μ : ℝ) :
    b.contourCenter μ =
      (μ * (b.B₂ - b.U⁻¹) + (1 - μ) * (b.B₁ + b.L)) / 2 := by
  unfold contourCenter contourLeft contourRight
  ring

/-- The radius is exactly the expression in equation (16). -/
theorem Bounds.contourRadius_paper (b : Bounds) (μ : ℝ) :
    b.contourRadius μ =
      (μ * (b.B₂ + b.U⁻¹) + (1 - μ) * (b.B₁ - b.L)) / 2 := by
  unfold contourRadius contourLeft contourRight
  ring

theorem Bounds.contourLeft_lt (b : Bounds) (μ : ℝ) (hμ : 0 < μ) :
    b.contourLeft μ < b.L := by
  have hi : 0 < b.U⁻¹ := inv_pos.mpr b.U_pos
  dsimp [contourLeft]
  nlinarith [mul_pos hμ (add_pos b.L_pos hi)]

theorem Bounds.contourRight_gt (b : Bounds) (μ : ℝ) (hμ : 0 < μ) :
    b.B₁ < b.contourRight μ := by
  dsimp [contourRight]
  nlinarith [mul_pos hμ (sub_pos.mpr b.B₁_lt_B₂)]

theorem Bounds.contourLeft_gt (b : Bounds) (μ : ℝ) (hμ : μ < 1) :
    -b.U⁻¹ < b.contourLeft μ := by
  have hi : 0 < b.U⁻¹ := inv_pos.mpr b.U_pos
  dsimp [contourLeft]
  nlinarith [mul_pos (sub_pos.mpr hμ) (add_pos b.L_pos hi)]

theorem Bounds.contourRadius_pos (b : Bounds) (μ : ℝ) (hμ : 0 < μ) :
    0 < b.contourRadius μ := by
  have h₁ := b.contourLeft_lt μ hμ
  have h₂ := b.contourRight_gt μ hμ
  have h₃ := b.L_lt_B₁
  dsimp [contourRadius]
  linarith

/-- Every point of the closed real rate interval lies strictly inside the circle. -/
theorem Bounds.interval_inside (b : Bounds) (μ : ℝ) (hμ : 0 < μ)
    (v : ℝ) (hv : v ∈ Set.Icc b.L b.B₁) :
    (v : ℂ) ∈ ball (b.contourCenter μ : ℂ) (b.contourRadius μ) := by
  rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  have h₁ := (b.contourLeft_lt μ hμ).trans_le hv.1
  have h₂ := hv.2.trans_lt (b.contourRight_gt μ hμ)
  dsimp [contourCenter, contourRadius]
  constructor <;> linarith

/-- The entire closed disk lies in the paper's open half-plane. -/
theorem Bounds.closedDisk_halfplane (b : Bounds) (μ : ℝ) (hμ : μ < 1)
    (w : ℂ) (hw : w ∈ closedBall (b.contourCenter μ : ℂ) (b.contourRadius μ)) :
    -b.U⁻¹ < w.re := by
  have hn := mem_closedBall_iff_norm.mp hw
  have hr := Complex.re_le_norm ((b.contourCenter μ : ℂ) - w)
  rw [norm_sub_rev] at hr
  simp only [Complex.sub_re, Complex.ofReal_re] at hr
  have hl := b.contourLeft_gt μ hμ
  dsimp [contourCenter, contourRadius] at hn hr
  linarith

noncomputable def Spatial.rateCircle (E : Spatial) (μ : ℝ) (hμ : 0 < μ) :
    Contour.RateCircle E.rate where
  center := (E.bounds.contourCenter μ : ℂ)
  radius := E.bounds.contourRadius μ
  radius_pos := E.bounds.contourRadius_pos μ hμ
  rate_inside := fun k => E.bounds.interval_inside μ hμ (E.rate k)
    ⟨(E.rate_lower k).le, (E.rate_upper k).le⟩

/-- Every geometric denominator is nonzero in the paper's open half-plane. -/
theorem Discrete.denominator_ne_zero_of_re (E : Discrete) (r : ℕ) (w : ℂ)
    (hre : -E.bounds.U⁻¹ < w.re) : 1 + (E.beta r : ℂ) * w ≠ 0 := by
  have hinv : E.bounds.U⁻¹ < (E.beta r)⁻¹ :=
    (inv_lt_inv₀ E.bounds.U_pos (E.beta_pos r)).mpr (E.beta_upper r)
  have hlow : -(E.beta r)⁻¹ < w.re := by linarith
  have hmul := mul_lt_mul_of_pos_left hlow (E.beta_pos r)
  simp only [mul_neg, mul_inv_cancel₀ (E.beta_pos r).ne'] at hmul
  intro hz
  have hreal := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hreal
  linarith

/-- The geometric poles are outside the closed disk of every circle (16). -/
theorem Discrete.denominator_ne_zero (E : Discrete) (μ : ℝ) (hμ : μ < 1)
    (r : ℕ) (w : ℂ)
    (hw : w ∈ closedBall (E.bounds.contourCenter μ : ℂ) (E.bounds.contourRadius μ)) :
    1 + (E.beta r : ℂ) * w ≠ 0 :=
  E.denominator_ne_zero_of_re r w (E.bounds.closedDisk_halfplane μ hμ w hw)

/-- An adapter for any enclosing circle satisfying the paper's half-plane condition. -/
noncomputable def Discrete.contourOfHalfplane (E : Discrete) (C : Contour.RateCircle E.rate)
    (hC : ∀ w ∈ closedBall C.center C.radius, -E.bounds.U⁻¹ < w.re) :
    Mixed.Contour E.toMixed where
  toRateCircle := C
  denominator_ne_zero := fun r w hw => E.denominator_ne_zero_of_re r w (hC w hw)

/-- The branch-free formula (14) on any enclosing circle in the permitted half-plane.
It is valid for every endpoint, without a path growth assumption. -/
theorem Discrete.proposition_2_1_circle (E : Discrete) (C : Contour.RateCircle E.rate)
    (hC : ∀ w ∈ closedBall C.center C.radius, -E.bounds.U⁻¹ < w.re)
    (r n x m : ℕ) :
    (Mixed.kernel E.toMixed r n x m : ℂ) =
      -1 / ((E.rate m : ℂ) * 2 * Real.pi * I) *
      ∮ w in C(C.center, C.radius), rho E.rate x w *
        ((∏ k ∈ Finset.range n,
            (1 - (E.alpha (r + k) : ℂ) * w) ^ (1 - Mixed.tau E.toMixed (r + k)) /
              (1 + (E.beta (r + k) : ℂ) * w) ^ Mixed.tau E.toMixed (r + k)) /
          rho E.rate (m + 1) w) := by
  rw [Mixed.proposition_2_1 E.toMixed (E.contourOfHalfplane C hC), Contour.kernel_paper]
  congr 2
  funext w
  simp only [Mixed.spectralProduct, Mixed.multiplier_paper]
  rfl

noncomputable def Discrete.admissibleContour (E : Discrete) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ < 1) :
    Mixed.Contour E.toMixed where
  toRateCircle := E.toSpatial.rateCircle μ hμ
  denominator_ne_zero := E.denominator_ne_zero μ hμ1

/-- Equation (14), discrete-time branch, for the circle family (16).
The numerator is the branch-free product from (56). -/
theorem Discrete.proposition_2_1 (E : Discrete) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ < 1)
    (r n x m : ℕ) :
    (Mixed.kernel E.toMixed r n x m : ℂ) =
      -(E.rate m : ℂ)⁻¹ * (2 * Real.pi * I)⁻¹ *
      ∮ w in C((E.bounds.contourCenter μ : ℂ), E.bounds.contourRadius μ),
        rho E.rate x w / rho E.rate (m + 1) w *
          ∏ k ∈ Finset.range n,
            (1 - (E.alpha (r + k) : ℂ) * w) ^ (1 - Mixed.tau E.toMixed (r + k)) /
              (1 + (E.beta (r + k) : ℂ) * w) ^ Mixed.tau E.toMixed (r + k) := by
  convert Mixed.proposition_2_1 E.toMixed (E.admissibleContour μ hμ hμ1) r n x m using 1
  unfold Contour.kernel
  congr 2
  funext w
  simp only [Mixed.spectralProduct, Mixed.multiplier_paper]
  rfl

/-- Equation (14), continuous-time branch, for the circle family (16). -/
theorem Spatial.proposition_2_1 (E : Spatial) (μ : ℝ) (hμ : 0 < μ)
    (t : ℝ≥0) (x m : ℕ) :
    (PureBirth.kernel E.toPureBirth t x m : ℂ) =
      -(E.rate m : ℂ)⁻¹ * (2 * Real.pi * I)⁻¹ *
      ∮ w in C((E.bounds.contourCenter μ : ℂ), E.bounds.contourRadius μ),
        rho E.rate x w / rho E.rate (m + 1) w * Complex.exp (-(t : ℂ) * w) :=
  PureBirth.proposition_2_1 E.toPureBirth (E.rateCircle μ hμ) t x m

end CollisionTail
