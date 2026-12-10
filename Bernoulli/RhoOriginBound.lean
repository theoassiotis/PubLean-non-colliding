module
public import Bernoulli.GaussianShiftMoment

/-! A quantitative bound for the fixed initial polynomial rho_x at zero. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

noncomputable def rhoErrorConstant (L : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => rhoErrorConstant L n * (1 + L⁻¹) + L⁻¹

 theorem rhoErrorConstant_nonneg (L : ℝ) (hL : 0 < L) (x : ℕ) : 0 ≤ rhoErrorConstant L x := by
  induction x with
  | zero => exact le_rfl
  | succ n ih => simp only [rhoErrorConstant]; positivity

 theorem rho_sub_one_bound (E : Spatial) (x : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖rho E.rate x w - 1‖ ≤ rhoErrorConstant E.bounds.L x * ‖w‖ := by
  induction x with
  | zero => simp [rho, rhoErrorConstant]
  | succ n ih =>
    have hi := (E.reciprocal_bounds n).2
    have hd : ‖w / (E.rate n : ℂ)‖ ≤ ‖w‖ * E.bounds.L⁻¹ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (E.rate_pos n), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)
    have hf : ‖1 - w / (E.rate n : ℂ)‖ ≤ 1 + E.bounds.L⁻¹ := by
      have hh := norm_sub_le (1 : ℂ) (w / (E.rate n : ℂ))
      rw [norm_one] at hh
      have h₁ := mul_le_mul_of_nonneg_right hw (inv_pos.mpr E.bounds.L_pos).le
      linarith
    rw [rho_succ]
    have he : rho E.rate n w * (1 - w / (E.rate n : ℂ)) - 1 =
        (rho E.rate n w - 1) * (1 - w / (E.rate n : ℂ)) - w / (E.rate n : ℂ) := by ring
    rw [he]
    have hh := norm_sub_le ((rho E.rate n w - 1) * (1 - w / (E.rate n : ℂ))) (w / (E.rate n : ℂ))
    rw [norm_mul] at hh
    have h₁ := mul_le_mul ih hf (norm_nonneg _) (by have := rhoErrorConstant_nonneg E.bounds.L E.bounds.L_pos n; positivity)
    apply hh.trans ((add_le_add h₁ hd).trans_eq ?_)
    simp only [rhoErrorConstant]
    ring

end CollisionTail
