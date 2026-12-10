module
public import Bernoulli.CircleCurve
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Two-piece closed C1 contours and affine segment integrals. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set MeasureTheory
namespace Contour

noncomputable def twoPiece (p q dp dq : ℝ → ℂ)
    (hp : ∀ t, HasDerivAt p (dp t) t) (hq : ∀ t, HasDerivAt q (dq t) t)
    (hcp : Continuous dp) (hcq : Continuous dq)
    (h₁ : p 1 = q 0) (h₂ : q 1 = p 0) : ClosedCurve where
  segments := 2
  duration := 1
  duration_pos := by norm_num
  vertex := ![p 0, p 1, p 0]
  path := ![p, q]
  velocity := ![dp, dq]
  derivative := by intro i t _; fin_cases i <;> simp <;> first | exact hp t | exact hq t
  velocity_continuous := by intro i; fin_cases i <;> simp <;> first | exact hcp.continuousOn | exact hcq.continuousOn
  start := by intro i; fin_cases i <;> simp [h₁]
  finish := by intro i; fin_cases i <;> simp [h₂]
  closed := by simp

theorem twoPiece_integral (p q dp dq : ℝ → ℂ)
    (hp : ∀ t, HasDerivAt p (dp t) t) (hq : ∀ t, HasDerivAt q (dq t) t)
    (hcp : Continuous dp) (hcq : Continuous dq) (h₁ : p 1 = q 0) (h₂ : q 1 = p 0)
    (f : ℂ → ℂ) :
    (twoPiece p q dp dq hp hq hcp hcq h₁ h₂).integral f =
      (∫ t in (0 : ℝ)..1, dp t * f (p t)) + (∫ t in (0 : ℝ)..1, dq t * f (q t)) := by
  simp [ClosedCurve.integral, twoPiece, Fin.sum_univ_two]

theorem affine_segment_integral (p v : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) :
    (∫ t in (0 : ℝ)..1, ((b - a : ℝ) : ℂ) * v ((b - a) * t + a) * f (p ((b - a) * t + a))) =
      ∫ t in a..b, v t * f (p t) := by
  have h := intervalIntegral.smul_integral_comp_mul_add
    (a := 0) (b := 1) (fun t => v t * f (p t)) (b - a) a
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at h
  rw [← h, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Complex.real_smul, mul_assoc]

end Contour
