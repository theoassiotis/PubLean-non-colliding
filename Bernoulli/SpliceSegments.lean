module
public import Bernoulli.SpliceGeometry
public import Bernoulli.TwoPieceCurve

/-! Actual positively oriented two-piece closed contours for the splice. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set MeasureTheory
open scoped Topology ContDiff
namespace Splice

noncomputable def blueSegment (f : ℂ → ℂ) (u R θ t : ℝ) : ℂ :=
  LocalDescent.curve f u ((-2 * phi R θ) * t + phi R θ)
noncomputable def shortSegment (c R θ t : ℝ) : ℂ :=
  Descent.circle c R ((-2 * θ) * t + θ)
noncomputable def longSegment (c R θ t : ℝ) : ℂ :=
  Descent.circle c R ((2 * θ - 2 * Real.pi) * t - θ)

noncomputable def blueVelocity (f : ℂ → ℂ) (u R θ t : ℝ) : ℂ :=
  ((-2 * phi R θ : ℝ) : ℂ) * LocalDescent.velocity f u ((-2 * phi R θ) * t + phi R θ)
noncomputable def circleVelocity (_c R a : ℝ) : ℂ :=
  (R : ℂ) * ((Real.sin a : ℂ) + I * (Real.cos a : ℂ))
noncomputable def shortVelocity (c R θ t : ℝ) : ℂ :=
  ((-2 * θ : ℝ) : ℂ) * circleVelocity c R ((-2 * θ) * t + θ)
noncomputable def longVelocity (c R θ t : ℝ) : ℂ :=
  ((2 * θ - 2 * Real.pi : ℝ) : ℂ) * circleVelocity c R ((2 * θ - 2 * Real.pi) * t - θ)

theorem circle_hasDerivAt (c R a : ℝ) : HasDerivAt (Descent.circle c R) (circleVelocity c R a) a := by
  have hcos := (Real.hasDerivAt_cos a).ofReal_comp
  have hsin := (Real.hasDerivAt_sin a).ofReal_comp
  convert! (((hcos.const_sub 1).add (hsin.const_mul I)).const_mul (R : ℂ)).const_add (c : ℂ) using 1
  simp [circleVelocity]

theorem circleVelocity_continuous (c R : ℝ) : Continuous (circleVelocity c R) := by
  unfold circleVelocity
  fun_prop

theorem blue_hasDerivAt (f : ℂ → ℂ) (u R θ t : ℝ) :
    HasDerivAt (blueSegment f u R θ) (blueVelocity f u R θ t) t := by
  convert! (LocalDescent.curve_hasDerivAt f u _).scomp t
    (((hasDerivAt_id t).const_mul (-2 * phi R θ)).add_const (phi R θ)) using 1
  simp [blueVelocity, Complex.real_smul]

theorem long_hasDerivAt (c R θ t : ℝ) :
    HasDerivAt (longSegment c R θ) (longVelocity c R θ t) t := by
  convert! (circle_hasDerivAt c R _).scomp t
    (((hasDerivAt_id t).const_mul (2 * θ - 2 * Real.pi)).sub_const θ) using 1
  simp [longVelocity, Complex.real_smul]

theorem blueVelocity_continuous (f : ℂ → ℂ) (u R θ : ℝ) : Continuous (blueVelocity f u R θ) := by
  have hc : Continuous (LocalDescent.velocity f u) := by
    have h := (LocalDescent.curve_contDiff f u).continuous_deriv (by simp)
    have heq : deriv (LocalDescent.curve f u) = LocalDescent.velocity f u :=
      funext (fun t => (LocalDescent.curve_hasDerivAt f u t).deriv)
    rwa [heq] at h
  exact continuous_const.mul (hc.comp (by fun_prop))

theorem longVelocity_continuous (c R θ : ℝ) : Continuous (longVelocity c R θ) :=
  continuous_const.mul ((circleVelocity_continuous c R).comp (by fun_prop))

theorem long_finish (c R θ : ℝ) : longSegment c R θ 1 = Descent.circle c R θ := by
  have harg : (2 * θ - 2 * Real.pi) * 1 - θ = θ - 2 * Real.pi := by ring
  simp only [longSegment, harg, Descent.circle, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

theorem blue_short_joins (f : ℂ → ℂ) (u R θ : ℝ) (hφ : phi R θ ≠ 0) :
    blueSegment f u R θ 1 = longSegment (center f u R θ) R θ 0 ∧
    longSegment (center f u R θ) R θ 1 = blueSegment f u R θ 0 := by
  constructor
  · have harg : (-2 * phi R θ) * 1 + phi R θ = -phi R θ := by ring
    change LocalDescent.curve f u ((-2 * phi R θ) * 1 + phi R θ) =
      Descent.circle (center f u R θ) R ((2 * θ - 2 * Real.pi) * 0 - θ)
    rw [harg]
    simpa only [red, mul_neg, speed_phi hφ, mul_zero, zero_sub] using
      (join_neg f u R θ hφ).symm
  · rw [long_finish]
    simpa only [blueSegment, mul_zero, zero_add, red, speed_phi hφ] using join_pos f u R θ hφ

noncomputable def closedCurve (f : ℂ → ℂ) (u R θ : ℝ) (hφ : phi R θ ≠ 0) : Contour.ClosedCurve :=
  Contour.twoPiece (blueSegment f u R θ) (longSegment (center f u R θ) R θ)
    (blueVelocity f u R θ) (longVelocity (center f u R θ) R θ)
    (blue_hasDerivAt f u R θ) (long_hasDerivAt (center f u R θ) R θ)
    (blueVelocity_continuous f u R θ) (longVelocity_continuous (center f u R θ) R θ)
    (blue_short_joins f u R θ hφ).1 (blue_short_joins f u R θ hφ).2

end Splice
