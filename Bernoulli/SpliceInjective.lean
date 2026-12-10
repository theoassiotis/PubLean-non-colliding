module
public import Bernoulli.SplicePatch

/-! Injectivity and the closed endpoint convention of Corollary 2.9. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open Complex Metric Set Filter
open scoped Topology
namespace Splice

theorem scaled_angle {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hπ : θ < Real.pi)
    (hv : v ∈ Ico (-extent R θ) (extent R θ)) :
    speed R θ * v ∈ Ico (-Real.pi) Real.pi := by
  have hs := speed_pos hR hθ hπ
  have he := speed_extent hθ.ne' (phi_pos hR hθ hπ).ne'
  have hl := mul_le_mul_of_nonneg_left hv.1 hs.le
  have hh := mul_lt_mul_of_pos_left hv.2 hs
  constructor <;> nlinarith

theorem outside_angle {R θ v : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hπ : θ < Real.pi)
    (hv : v ∉ Icc (-phi R θ) (phi R θ)) : θ < |speed R θ * v| := by
  have hs := speed_pos hR hθ hπ
  have he := speed_phi (phi_pos hR hθ hπ).ne'
  have hav : phi R θ < |v| := lt_of_not_ge (fun h => hv (abs_le.mp h))
  rw [abs_mul, abs_of_pos hs]
  nlinarith

theorem curve_continuous (f : ℂ → ℂ) (u R θ : ℝ) (hφ : 0 < phi R θ) :
    Continuous (curve f u R θ) := by
  change Continuous (patch (LocalDescent.curve f u) (red f u R θ) (-phi R θ) (phi R θ))
  apply patch_continuous _ _ _ _ (by linarith)
    (join_neg f u R θ hφ.ne').symm (join_pos f u R θ hφ.ne').symm
    (LocalDescent.curve_contDiff f u).continuous
  exact (Descent.circle_contDiff _ _).continuous.comp (by unfold speed; fun_prop)

theorem curve_injective (f : ℂ → ℂ) (u R θ d : ℝ) (hR : 0 < R)
    (hθ : 0 < θ) (hπ : θ < Real.pi / 2)
    (hc : |center f u R θ| < d) (hd : 2 * d < R)
    (hloc : ∀ v ∈ Icc (-phi R θ) (phi R θ), (LocalDescent.curve f u v).re ≤ d) :
    InjOn (curve f u R θ) (Ico (-extent R θ) (extent R θ)) := by
  have hπ' : θ < Real.pi := by linarith [Real.pi_pos]
  have hs := speed_pos hR hθ hπ'
  intro x hx y hy hxy
  by_cases hxl : x ∈ Icc (-phi R θ) (phi R θ) <;>
    by_cases hyl : y ∈ Icc (-phi R θ) (phi R θ)
  · simp only [curve, ite_eq_left hxl, ite_eq_left hyl] at hxy
    exact LocalDescent.curve_injective f u hxy
  · simp only [curve, ite_eq_left hxl, ite_eq_right hyl] at hxy
    exact (circle_separation _ R θ (speed R θ * y) d (LocalDescent.curve f u x) hR hθ hπ
      (scaled_angle hR hθ hπ' hy) (outside_angle hR hθ hπ' hyl) hc hd (hloc x hxl)
      (by simpa only [LocalDescent.curve_im, abs_le, mem_Icc] using hxl) hxy.symm).elim
  · simp only [curve, ite_eq_right hxl, ite_eq_left hyl] at hxy
    exact (circle_separation _ R θ (speed R θ * x) d (LocalDescent.curve f u y) hR hθ hπ
      (scaled_angle hR hθ hπ' hx) (outside_angle hR hθ hπ' hxl) hc hd (hloc y hyl)
      (by simpa only [LocalDescent.curve_im, abs_le, mem_Icc] using hyl) hxy).elim
  · simp only [curve, ite_eq_right hxl, ite_eq_right hyl, red] at hxy
    exact (mul_left_cancel₀ hs.ne') ((Descent.circle_injective _ R hR)
      (scaled_angle hR hθ hπ' hx) (scaled_angle hR hθ hπ' hy) hxy)

theorem curve_endpoints (f : ℂ → ℂ) (u R θ : ℝ) (hR : 0 < R)
    (hθ : 0 < θ) (hπ : θ < Real.pi) :
    curve f u R θ (extent R θ) = curve f u R θ (-extent R θ) := by
  have hφ := phi_lt_extent hR hθ hπ
  have hp := phi_pos hR hθ hπ
  have he := speed_extent hθ.ne' hp.ne'
  have h₁ : extent R θ ∉ Icc (-phi R θ) (phi R θ) := fun h => (not_le.mpr hφ) h.2
  have h₂ : -extent R θ ∉ Icc (-phi R θ) (phi R θ) := fun h => by linarith [h.1]
  simp only [curve, ite_eq_right h₁, ite_eq_right h₂, red, he, mul_neg]
  apply Complex.ext <;> simp

end Splice
