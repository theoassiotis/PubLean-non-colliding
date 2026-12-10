module

public import Bernoulli.CurvePoles

/-! Mathlib circle integrals as actual piecewise C1 curve integrals. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Set

namespace Contour

noncomputable def circleCurve (c : ℂ) (R : ℝ) : ClosedCurve where
  segments := 1
  duration := 2 * Real.pi
  duration_pos := Real.two_pi_pos
  vertex := fun _ => circleMap c R 0
  path := fun _ => circleMap c R
  velocity := fun _ t => circleMap 0 R t * I
  derivative := fun _ t _ => hasDerivAt_circleMap c R t
  velocity_continuous := fun _ => (continuous_circleMap _ _).continuousOn.mul continuousOn_const
  start := fun _ => rfl
  finish := fun _ => (periodic_circleMap c R).eq
  closed := rfl

theorem circleCurve_integral (c : ℂ) (R : ℝ) (f : ℂ → ℂ) :
    (circleCurve c R).integral f = ∮ z in C(c, R), f z := by
  simp only [ClosedCurve.integral, circleCurve, Fin.sum_univ_one, circleIntegral,
    deriv_circleMap, smul_eq_mul]

theorem circleCurve_trace_subset (c : ℂ) (R : ℝ) (hR : 0 ≤ R) :
    (circleCurve c R).trace ⊆ sphere c R := by
  intro z hz
  obtain ⟨i, t, _, rfl⟩ := mem_iUnion.mp hz
  exact circleMap_mem_sphere c hR t

theorem circleCurve_windingIndex (c a : ℂ) (R : ℝ) (ha : a ∈ ball c R) :
    (circleCurve c R).windingIndex a = 1 := by
  unfold ClosedCurve.windingIndex
  rw [circleCurve_integral, circleIntegral.integral_sub_inv_of_mem_ball ha,
    div_self two_pi_I_ne_zero]

end Contour
