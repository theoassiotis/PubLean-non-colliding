module

public import Bernoulli.PhaseFunctions
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! The geometry and scalar distance calculation for the circle in Proposition 2.7. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Metric Set
open scoped ComplexConjugate ContDiff

namespace Descent

/-- The exact parametrization in Proposition 2.7, with its radius explicit. -/
noncomputable def circle (u R θ : ℝ) : ℂ :=
  (u : ℂ) + (R : ℂ) * ((1 - (Real.cos θ : ℂ)) + I * (Real.sin θ : ℂ))

@[simp] theorem circle_re (u R θ : ℝ) : (circle u R θ).re = u + R * (1 - Real.cos θ) := by
  simp only [circle, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.one_re, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, add_zero, sub_zero]
@[simp] theorem circle_im (u R θ : ℝ) : (circle u R θ).im = R * Real.sin θ := by
  simp only [circle, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, Complex.one_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, one_mul]
@[simp] theorem circle_zero (u R : ℝ) : circle u R 0 = (u : ℂ) := by simp [circle]

theorem circle_neg_pi (u R : ℝ) : circle u R (-Real.pi) = ((u + 2 * R : ℝ) : ℂ) := by
  norm_num [circle]
  ring

theorem circle_eq_circleMap (u R θ : ℝ) :
    circle u R θ = ((u + R : ℝ) : ℂ) - conj (circleMap 0 R θ) := by
  apply Complex.ext <;> simp only [circle_re, circle_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, circleMap_zero_re, circleMap_zero_im] <;> ring

theorem circle_contDiff (u R : ℝ) : ContDiff ℝ ∞ (circle u R) := by
  have hc : ContDiff ℝ ∞ (fun θ => (Real.cos θ : ℂ)) := by
    convert! Complex.ofRealCLM.contDiff.comp Real.contDiff_cos using 1
  have hs : ContDiff ℝ ∞ (fun θ => (Real.sin θ : ℂ)) := by
    convert! Complex.ofRealCLM.contDiff.comp Real.contDiff_sin using 1
  convert! contDiff_const.add (contDiff_const.mul
    ((contDiff_const.sub hc).add (contDiff_const.mul hs))) using 1

theorem circle_injective (u R : ℝ) (hR : 0 < R) : InjOn (circle u R) (Ico (-Real.pi) Real.pi) := by
  intro θ hθ η hη heq
  apply injOn_circleMap_of_abs_sub_le' (c := (0 : ℂ)) hR.ne' (by linarith) hθ hη
  simp only [circle_eq_circleMap] at heq
  exact star_injective (sub_right_injective heq)

theorem circle_mem_sphere (u R θ : ℝ) (hR : 0 ≤ R) :
    circle u R θ ∈ sphere ((u + R : ℝ) : ℂ) R := by
  rw [mem_sphere_iff_norm, circle_eq_circleMap]
  simp only [sub_sub_cancel_left, norm_neg, norm_conj, norm_circleMap_zero, abs_of_nonneg hR]

theorem circle_eq_angle (u R θ : ℝ) :
    circle u R θ = circleMap ((u + R : ℝ) : ℂ) R (Real.pi - θ) := by
  have heq : circleMap ((u + R : ℝ) : ℂ) R (Real.pi - θ) =
      ((u + R : ℝ) : ℂ) + circleMap 0 R (Real.pi - θ) := by simp only [circleMap, zero_add]
  rw [heq]
  apply Complex.ext <;>
    simp only [circle_re, circle_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, circleMap_zero_re, circleMap_zero_im, Real.cos_pi_sub,
      Real.sin_pi_sub, zero_add]
  ring

/-- The half-open parametrization traces the entire circle exactly once. -/
theorem circle_image (u R : ℝ) (hR : 0 < R) :
    circle u R '' Ico (-Real.pi) Real.pi = sphere ((u + R : ℝ) : ℂ) R := by
  apply Set.Subset.antisymm
  · rintro _ ⟨θ, _, rfl⟩
    exact circle_mem_sphere u R θ hR.le
  · intro z hz
    have hz' : z ∈ sphere ((u + R : ℝ) : ℂ) |R| := by
      simpa only [abs_of_pos hR] using hz
    rw [← image_circleMap_Ioc] at hz'
    obtain ⟨η, hη, rfl⟩ := hz'
    refine ⟨Real.pi - η, ⟨by linarith [hη.2], by linarith [hη.1]⟩, ?_⟩
    rw [circle_eq_angle]
    congr 1
    ring

/-- Squared distance from a real pole, written without complex division. -/
noncomputable def distanceSq (a u R θ : ℝ) : ℝ :=
  (a - u - R) ^ 2 + R ^ 2 + 2 * R * (a - u - R) * Real.cos θ

theorem distanceSq_eq_normSq (a u R θ : ℝ) :
    distanceSq a u R θ = normSq ((a : ℂ) - circle u R θ) := by
  simp only [distanceSq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, circle_re, circle_im, zero_sub]
  linear_combination -(R ^ 2) * Real.sin_sq_add_cos_sq θ

theorem distanceSq_pos (a u R θ : ℝ) (h : circle u R θ ≠ (a : ℂ)) :
    0 < distanceSq a u R θ := by
  rw [distanceSq_eq_normSq]
  exact Complex.normSq_pos.mpr (sub_ne_zero.mpr h.symm)

theorem distanceSq_hasDerivAt (a u R θ : ℝ) :
    HasDerivAt (distanceSq a u R) (2 * R * (u + R - a) * Real.sin θ) θ := by
  convert! ((Real.hasDerivAt_cos θ).const_mul (2 * R * (a - u - R))).const_add
    ((a - u - R) ^ 2 + R ^ 2) using 1
  ring

end Descent
