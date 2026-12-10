module
public import Bernoulli.Proposition33

/-! Elementary log comparisons for the inverse-rate exponential observable.
These estimates require (A1) only. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

noncomputable def inverseRateCoordinate (rate : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (rate k)⁻¹

theorem log_one_add_lower (z : ℝ) (hz : -(1 / 2 : ℝ) ≤ z) :
    z - 2 * z ^ 2 ≤ Real.log (1 + z) := by
  have hp : 0 < 1 + z := by linarith
  have hh := Real.one_sub_inv_le_log_of_pos hp
  have he : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
  rw [he] at hh
  apply le_trans _ hh
  apply (le_div_iff₀ hp).mpr
  nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1 + 2 * z by linarith)]

theorem rpow_le_exp (p x : ℝ) (hp : 0 < p) (hx : 0 ≤ x) :
    x ^ p ≤ (p + 1) ^ p * Real.exp x := by
  by_cases hx₀ : x = 0
  · simp only [hx₀, Real.zero_rpow hp.ne', Real.exp_zero, mul_one]
    positivity
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx₀)
  have hp₁ : 0 < p + 1 := by linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hxpos hp₁)
  rw [Real.log_div hxpos.ne' hp₁.ne'] at hh
  have hm := mul_le_mul_of_nonneg_left hh hp.le
  have hfrac : p * (x / (p + 1) - 1) ≤ x := by
    have h₁ : p * x / (p + 1) ≤ x := (div_le_iff₀ hp₁).mpr (by nlinarith)
    have he : p * (x / (p + 1) - 1) = p * x / (p + 1) - p := by ring
    rw [he]
    linarith
  rw [Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hp₁, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem rho_exponential_lower (E : Spatial) (m : ℕ) (w : ℝ) (hw : |w| ≤ E.bounds.L / 2) :
    Real.exp ((-w - (2 / E.bounds.L) * w ^ 2) * inverseRateCoordinate E.rate m) ≤ realRho E.rate m w := by
  have hL := E.bounds.L_pos
  have hfactor (k : ℕ) : 0 < 1 - w / E.rate k := by
    apply sub_pos.mpr
    apply (div_lt_one (E.rate_pos k)).mpr
    have hh := le_abs_self w
    linarith [E.rate_lower k]
  have hterm (k : ℕ) : (-w - (2 / E.bounds.L) * w ^ 2) * (E.rate k)⁻¹ ≤
      Real.log (1 - w / E.rate k) := by
    have hk := E.rate_pos k
    have hi := (E.reciprocal_bounds k).2
    have hi₀ := (inv_pos.mpr hk).le
    have hsmall : -(1 / 2 : ℝ) ≤ -w / E.rate k := by
      apply (le_div_iff₀ hk).mpr
      have hh := le_abs_self w
      linarith [E.rate_lower k]
    have hh := log_one_add_lower (-w / E.rate k) hsmall
    rw [neg_div, ← sub_eq_add_neg] at hh
    have hsq := mul_le_mul_of_nonneg_left hi (show 0 ≤ (E.rate k)⁻¹ * w ^ 2 by positivity)
    simp only [div_eq_mul_inv] at hh ⊢
    nlinarith
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range m) => hterm k)
  rw [← Finset.mul_sum] at hsum
  have he : Real.exp (∑ k ∈ Finset.range m, Real.log (1 - w / E.rate k)) = realRho E.rate m w := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl (fun k _ => Real.exp_log (hfactor k))
  exact (Real.exp_le_exp.mpr hsum).trans_eq he

noncomputable def Bounds.momentRadius (b : Bounds) : ℝ := b.Rminus / 4
theorem Bounds.momentRadius_pos (b : Bounds) : 0 < b.momentRadius := div_pos b.Rminus_pos (by norm_num)
theorem Bounds.momentRadius_lt (b : Bounds) : b.momentRadius < b.Rminus := by
  dsimp [momentRadius]
  linarith [b.Rminus_pos]
theorem Bounds.momentRadius_le_L (b : Bounds) : b.momentRadius ≤ b.L / 4 := by
  exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
theorem Bounds.momentRadius_mul_U (b : Bounds) : b.U * b.momentRadius ≤ 1 / 4 := by
  have hh := mul_le_mul_of_nonneg_left (min_le_right b.L b.U⁻¹) b.U_pos.le
  rw [mul_inv_cancel₀ b.U_pos.ne'] at hh
  dsimp [momentRadius, Bounds.Rminus]
  linarith

end CollisionTail
