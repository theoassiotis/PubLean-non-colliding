module
public import Bernoulli.CurvatureReplacement

/-! Real power bounds for replacing the curvature in Gaussian moments. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set
namespace Saddle

theorem curvature_power_le (b σ p : ℝ) (hσ : 0 < σ) (hb : σ ^ 2 / 2 ≤ b) (hp : p ≤ 0) :
    b ^ p ≤ (2 : ℝ) ^ (-p) * σ ^ (2 * p) := by
  have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < σ ^ 2 / 2) hb hp
  rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast_mul hσ.le,
    div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hh
  norm_num only [Nat.cast_ofNat] at hh
  simpa only [mul_comm] using hh

noncomputable def powerLipschitzConstant (p : ℝ) : ℝ := |p| * (1 / 2 : ℝ) ^ (p - 1)

theorem power_lipschitz (p a : ℝ) (hp : p ≤ 0) (ha : a ∈ Icc (1 / 2 : ℝ) 2) :
    |a ^ p - 1| ≤ powerLipschitzConstant p * |a - 1| := by
  have hd (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) 2) :
      HasDerivWithinAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) (Icc (1 / 2 : ℝ) 2) x := by
    have hxpos : 0 < x := by linarith [hx.1]
    exact (Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')).hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) 2) :
      ‖p * x ^ (p - 1)‖ ≤ powerLipschitzConstant p := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1 (by linarith)) (abs_nonneg p)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc (1 / 2 : ℝ) 2)
    (show (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 by norm_num) ha
  simpa only [Real.one_rpow, Real.norm_eq_abs] using hh

theorem curvature_power_error (b σ p ε : ℝ) (hσ : 0 < σ) (hp : p ≤ 0)
    (hb : b / σ ^ 2 ∈ Icc (1 / 2 : ℝ) 2) (he : |b - σ ^ 2| ≤ ε * σ ^ 2) :
    |b ^ p - σ ^ (2 * p)| ≤ powerLipschitzConstant p * ε * σ ^ (2 * p) := by
  have hσsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hratio : |b / σ ^ 2 - 1| ≤ ε := by
    rw [← div_self hσsq.ne', ← sub_div, abs_div, abs_of_pos hσsq, div_le_iff₀ hσsq]
    exact he
  have hl := (power_lipschitz p (b / σ ^ 2) hp hb).trans
    (mul_le_mul_of_nonneg_left hratio (by dsimp [powerLipschitzConstant]; positivity))
  have hpow : b ^ p = σ ^ (2 * p) * (b / σ ^ 2) ^ p := by
    have hs : σ ^ (2 * p) = (σ ^ 2) ^ p := Real.rpow_natCast_mul hσ.le 2 p
    rw [hs, ← Real.mul_rpow (by positivity) (by linarith [hb.1])]
    congr 1
    field_simp
  rw [hpow, ← mul_sub_one, abs_mul, abs_of_nonneg (Real.rpow_nonneg hσ.le _)]
  exact (mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hσ.le _)).trans_eq (by ring)

end Saddle
