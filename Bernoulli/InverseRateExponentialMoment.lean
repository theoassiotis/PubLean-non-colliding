module
public import Bernoulli.InverseRateMomentModel

/-! Uniform exponential moments of the normalized inverse-rate coordinate. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail
namespace InverseRateMomentModel
variable {T : Type} (M : InverseRateMomentModel T)

noncomputable def momentConstant (x : ℕ) : ℝ :=
  (1 + M.spatial.bounds.momentRadius / M.spatial.bounds.L) ^ x *
    Real.exp (((2 / M.spatial.bounds.L) * M.B + M.D) * M.spatial.bounds.momentRadius ^ 2)

noncomputable def centeredRho (t : T) (w : ℝ) (m : ℕ) : ℝ :=
  realRho M.spatial.rate m w * Real.exp ((w + (2 / M.spatial.bounds.L) * w ^ 2) * M.mean t)

 theorem realRho_integrable (t : T) (x : ℕ) (w : ℝ)
    (hw : |w| ≤ M.spatial.bounds.momentRadius) :
    Integrable (fun m => realRho M.spatial.rate m w) (M.law t x) := by
  have hwL : w < M.spatial.bounds.L := by
    have := M.spatial.bounds.momentRadius_le_L
    have := M.spatial.bounds.L_pos
    linarith [le_abs_self w]
  simpa only [norm_rho_ofReal M.spatial _ w hwL] using (M.rho_integrable t x w hw).norm

 theorem centeredRho_integrable (t : T) (x : ℕ) (w : ℝ)
    (hw : |w| ≤ M.spatial.bounds.momentRadius) :
    Integrable (M.centeredRho t w) (M.law t x) :=
  (M.realRho_integrable t x w hw).mul_const _

 theorem centeredRho_integral_le (t : T) (x : ℕ) (w : ℝ)
    (hw : |w| ≤ M.spatial.bounds.momentRadius)
    (hsq : (1 + M.clock t) * w ^ 2 ≤ M.spatial.bounds.momentRadius ^ 2) :
    (∫ m, M.centeredRho t w m ∂M.law t x) ≤ M.momentConstant x := by
  have hL := M.spatial.bounds.L_pos
  have hδ := M.spatial.bounds.momentRadius_pos
  have hwL : w < M.spatial.bounds.L := by
    linarith [M.spatial.bounds.momentRadius_le_L, le_abs_self w]
  have hnon (m : ℕ) := (realRho_pos M.spatial m w hwL).le
  have hcast : (∫ m, rho M.spatial.rate m (w : ℂ) ∂M.law t x) =
      ((∫ m, realRho M.spatial.rate m w ∂M.law t x : ℝ) : ℂ) := by
    simp_rw [rho_ofReal]
    exact integral_ofReal
  have hi := M.rho_bound t x w hw
  rw [hcast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg hnon)] at hi
  have hr := Saddle.rho_norm_le M.spatial.rate M.spatial.bounds.L M.spatial.bounds.momentRadius hL
    (fun k => (M.spatial.rate_lower k).le) x (w : ℂ)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hw)
  have hq : 0 ≤ 2 / M.spatial.bounds.L := by positivity
  have hm := mul_le_mul_of_nonneg_left (M.mean_le t)
    (show 0 ≤ (2 / M.spatial.bounds.L) * w ^ 2 by positivity)
  have hc : 0 ≤ (2 / M.spatial.bounds.L) * M.B + M.D := by
    have := M.B_pos; have := M.D_pos; positivity
  have hbound := mul_le_mul_of_nonneg_left hsq hc
  have he : (-M.mean t * w + M.D * (1 + M.clock t) * w ^ 2) +
      (w + (2 / M.spatial.bounds.L) * w ^ 2) * M.mean t ≤
      ((2 / M.spatial.bounds.L) * M.B + M.D) * M.spatial.bounds.momentRadius ^ 2 := by nlinarith
  unfold centeredRho
  rw [integral_mul_const]
  calc
    _ ≤ (‖rho M.spatial.rate x (w : ℂ)‖ *
        Real.exp (-M.mean t * w + M.D * (1 + M.clock t) * w ^ 2)) *
        Real.exp ((w + (2 / M.spatial.bounds.L) * w ^ 2) * M.mean t) :=
      mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le
    _ = ‖rho M.spatial.rate x (w : ℂ)‖ * Real.exp
        ((-M.mean t * w + M.D * (1 + M.clock t) * w ^ 2) +
          (w + (2 / M.spatial.bounds.L) * w ^ 2) * M.mean t) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ M.momentConstant x := mul_le_mul hr (Real.exp_le_exp.mpr he)
      (Real.exp_pos _).le (by positivity)

 theorem exp_centered_le (t : T) (u : ℝ) (hu : 0 < u)
    (hud : u ≤ M.spatial.bounds.momentRadius) (m : ℕ) :
    Real.exp ((u / 2) * |inverseRateCoordinate M.spatial.rate m - M.mean t|) ≤
      M.centeredRho t (-u) m + M.centeredRho t u m := by
  have hL := M.spatial.bounds.L_pos
  have huL : u ≤ M.spatial.bounds.L / 2 := by linarith [M.spatial.bounds.momentRadius_le_L]
  have hqu : (2 / M.spatial.bounds.L) * u ≤ 1 / 2 := by
    have : (2 / M.spatial.bounds.L) * u = (2 * u) / M.spatial.bounds.L := by ring
    rw [this]
    exact (div_le_iff₀ hL).mpr (by linarith [M.spatial.bounds.momentRadius_le_L])
  have hcoef : u / 2 ≤ u - (2 / M.spatial.bounds.L) * u ^ 2 := by
    have := mul_le_mul_of_nonneg_right hqu hu.le
    nlinarith
  have hnon (w : ℝ) (hw : |w| ≤ M.spatial.bounds.L / 2) : 0 ≤ M.centeredRho t w m := by
    unfold centeredRho
    have hwL : w < M.spatial.bounds.L := by linarith [le_abs_self w]
    exact mul_nonneg (realRho_pos M.spatial m w hwL).le (Real.exp_pos _).le
  have hlo (w : ℝ) (hw : |w| ≤ M.spatial.bounds.L / 2) :
      Real.exp ((-w - (2 / M.spatial.bounds.L) * w ^ 2) *
        (inverseRateCoordinate M.spatial.rate m - M.mean t)) ≤ M.centeredRho t w m := by
    have hh := mul_le_mul_of_nonneg_right (rho_exponential_lower M.spatial m w hw)
      (Real.exp_pos ((w + (2 / M.spatial.bounds.L) * w ^ 2) * M.mean t)).le
    rw [← Real.exp_add] at hh
    calc
      _ = Real.exp ((-w - (2 / M.spatial.bounds.L) * w ^ 2) * inverseRateCoordinate M.spatial.rate m +
          (w + (2 / M.spatial.bounds.L) * w ^ 2) * M.mean t) := by congr 1; ring
      _ ≤ _ := hh
  by_cases hs : 0 ≤ inverseRateCoordinate M.spatial.rate m - M.mean t
  · rw [abs_of_nonneg hs]
    have hh := hlo (-u) (by simpa [abs_of_pos hu] using huL)
    apply le_trans _ (le_add_of_le_of_nonneg hh (hnon u (by simpa [abs_of_pos hu] using huL)))
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hcoef) hs]
  · rw [abs_of_neg (lt_of_not_ge hs)]
    have hh := hlo u (by simpa [abs_of_pos hu] using huL)
    apply le_trans _ (le_add_of_nonneg_of_le (hnon (-u) (by simpa [abs_of_pos hu] using huL)) hh)
    apply Real.exp_le_exp.mpr
    have hq : 0 ≤ (2 / M.spatial.bounds.L) * u ^ 2 := by positivity
    nlinarith

end InverseRateMomentModel
end CollisionTail
