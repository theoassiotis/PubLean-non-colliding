module
public import Bernoulli.InverseRateExponential

/-! A quadratic bound on the actual temporal spectral product, using (A1)
alone and an arbitrary Bernoulli/geometric schedule. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

theorem inverse_one_add_exp_bound (z : ℝ) (hz : -(1 / 2 : ℝ) ≤ z) :
    (1 + z)⁻¹ ≤ Real.exp (-z + 2 * z ^ 2) := by
  have hp : 0 < 1 + z := by linarith
  have he : (1 + z)⁻¹ = Real.exp (-Real.log (1 + z)) := by rw [Real.exp_neg, Real.exp_log hp]
  rw [he]
  exact Real.exp_le_exp.mpr (by linarith [log_one_add_lower z hz])

theorem Discrete.multiplier_norm_bound (E : Discrete) (k : ℕ) (w : ℝ)
    (hw : |w| ≤ E.bounds.momentRadius) :
    ‖Mixed.multiplier E.toMixed k (w : ℂ)‖ ≤
      Real.exp (-E.meanIncrement k * w + 2 * E.bounds.U ^ 2 * w ^ 2) := by
  have hL := E.bounds.L_pos
  have hU := E.bounds.U_pos
  have ha := E.alpha_pos k
  have hb := E.beta_pos k
  have hαL : E.alpha k * E.bounds.L ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left
      (E.bounds.L_lt_B₁.trans (E.bounds.B₁_lt_B₂.trans (E.alpha_inv_lower k))).le ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at hh
  have hαw : |E.alpha k * w| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos ha]
    have hh := mul_le_mul_of_nonneg_left (hw.trans E.bounds.momentRadius_le_L) ha.le
    nlinarith
  have hβw : |E.beta k * w| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos hb]
    have hh := mul_le_mul_of_nonneg_left hw hb.le
    have hi := mul_le_mul_of_nonneg_right (E.beta_upper k).le E.bounds.momentRadius_pos.le
    have hbound := E.bounds.momentRadius_mul_U
    nlinarith
  cases h : E.geometric k
  · simp only [Mixed.multiplier, Discrete.toMixed, h, Bool.false_eq_true, ite_false,
      Discrete.meanIncrement]
    have he : (1 - (E.alpha k : ℂ) * (w : ℂ)) = ((1 - E.alpha k * w : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [(abs_le.mp hαw).2])]
    have hh := Real.add_one_le_exp (-E.alpha k * w)
    have hh₁ : 1 - E.alpha k * w ≤ Real.exp (-E.alpha k * w) := by
      simpa only [sub_eq_add_neg, neg_mul, add_comm] using hh
    exact hh₁.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (E.bounds.U * w)]))
  · simp only [Mixed.multiplier, Discrete.toMixed, h, ite_true, Discrete.meanIncrement]
    have he : (1 + (E.beta k : ℂ) * (w : ℂ)) = ((1 + E.beta k * w : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_inv, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [(abs_le.mp hβw).1])]
    have hh := inverse_one_add_exp_bound (E.beta k * w) (by linarith [(abs_le.mp hβw).1])
    apply hh.trans
    apply Real.exp_le_exp.mpr
    have hsq := pow_le_pow_left₀ hb.le (E.beta_upper k).le 2
    have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg w)
    nlinarith

theorem Discrete.spectral_norm_bound (E : Discrete) (t : ℕ) (w : ℝ)
    (hw : |w| ≤ E.bounds.momentRadius) :
    ‖Mixed.spectralProduct E.toMixed 0 t (w : ℂ)‖ ≤
      Real.exp (-E.meanSum t * w + 2 * E.bounds.U ^ 2 * (t : ℝ) * w ^ 2) := by
  rw [Mixed.spectralProduct, norm_prod]
  simp only [Nat.zero_add]
  have hh : (∏ k ∈ Finset.range t, ‖Mixed.multiplier E.toMixed k (w : ℂ)‖) ≤
      ∏ k ∈ Finset.range t, Real.exp (-E.meanIncrement k * w + 2 * E.bounds.U ^ 2 * w ^ 2) :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => E.multiplier_norm_bound k w hw)
  apply hh.trans_eq
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Discrete.meanSum]
  ring

end CollisionTail
