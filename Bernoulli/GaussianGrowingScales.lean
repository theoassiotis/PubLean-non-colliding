module
public import Bernoulli.GaussianCharacteristicLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Deterministic estimates for a growing frequency window. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail.ScaleData
variable {T : Type} [SemilatticeSup T] [Nonempty T] (S : ScaleData T)

 theorem logScale_power_sigma_inv (hm : Tendsto S.mean atTop atTop) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) :
    Tendsto (fun t => S.gaussianLogScale t ^ a / S.sigma t ^ b) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_rpow_atTop a hb).tendsto_div_nhds_zero.comp (S.sigma_tendsto hm)
  apply squeeze_zero' _ _ hh
  · filter_upwards [S.gaussianLogScale_pos_eventually hm, S.sigma_pos_eventually hm] with t ht hσ
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hσ.le _)
  · filter_upwards [S.gaussianLogScale_upper hm, S.gaussianLogScale_pos_eventually hm,
      ((Real.tendsto_log_atTop.comp (S.sigma_tendsto hm)).eventually (eventually_ge_atTop 2)),
      S.sigma_pos_eventually hm]
      with t ht hpos hlog hσ
    dsimp only [Function.comp_apply] at hlog
    have hcmp : S.gaussianLogScale t ≤ Real.log (S.sigma t) := by linarith
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith) hcmp ha) (Real.rpow_nonneg hσ.le _)

noncomputable def gaussianFrequency (t : T) : ℝ := S.gaussianLogScale t ^ (5 / 12 : ℝ)

 theorem gaussianFrequency_one_le (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, 1 ≤ S.gaussianFrequency t := by
  filter_upwards [S.gaussianLogScale_pos_eventually hm] with t ht
  exact Real.one_le_rpow ht (by norm_num)

 theorem gaussianFrequency_pow_sigma (hm : Tendsto S.mean atTop atTop) (n : ℕ) :
    Tendsto (fun t => S.gaussianFrequency t ^ n / S.sigma t) atTop (𝓝 0) := by
  have hh := S.logScale_power_sigma_inv hm ((5 / 12 : ℝ) * n) 1 (by positivity) (by norm_num)
  apply hh.congr'
  filter_upwards [S.gaussianLogScale_pos_eventually hm] with t ht
  dsimp [gaussianFrequency]
  rw [Real.rpow_one, ← Real.rpow_mul_natCast (by linarith : 0 ≤ S.gaussianLogScale t)]

 theorem gaussianFrequency_sq_sqrt_gamma (hm : Tendsto S.mean atTop atTop) :
    Tendsto (fun t => S.gaussianFrequency t ^ 2 * Real.sqrt (S.gamma t)) atTop (𝓝 0) := by
  have hh := S.gaussianLogScale_power_gamma hm ((5 / 12 : ℝ) * 2) (1 / 2) (by norm_num)
  apply hh.congr'
  filter_upwards [S.gaussianLogScale_pos_eventually hm] with t ht
  dsimp [gaussianFrequency]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ S.gaussianLogScale t)]
  norm_num

/-- Sublinear exponentials in log(1/gamma), times any positive power of
 gamma, dominate every polynomial in that logarithm. -/
 theorem logScale_sublinear_exp (hm : Tendsto S.mean atTop atTop) (a b C r : ℝ)
    (hb : 0 < b) (_hC : 0 ≤ C) (hr : r < 1) :
    Tendsto (fun t => S.gaussianLogScale t ^ a * Real.exp (C * S.gaussianLogScale t ^ r) * S.gamma t ^ b)
      atTop (𝓝 0) := by
  have hL := S.gaussianLogScale_tendsto hm
  have hsmall : Tendsto (fun t => C * S.gaussianLogScale t ^ (r - 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, neg_neg, mul_zero] using ((tendsto_rpow_neg_atTop (by linarith : 0 < -(r - 1))).comp hL).const_mul C
  have hmain := (S.gaussianLogScale_power_gamma hm a (b / 2) (half_pos hb)).mul_const (Real.exp (b / 2))
  simp only [zero_mul] at hmain
  apply squeeze_zero' _ _ hmain
  · filter_upwards [S.gaussianLogScale_pos_eventually hm, S.gamma_pos_eventually hm] with t ht hγ
    have hL₀ : 0 ≤ S.gaussianLogScale t := by linarith
    positivity
  filter_upwards [S.gaussianLogScale_pos_eventually hm, S.gamma_pos_eventually hm,
    hsmall.eventually (gt_mem_nhds (half_pos hb))] with t hLpos hγ hsmall
  have hL₀ : 0 < S.gaussianLogScale t := by linarith
  have he : C * S.gaussianLogScale t ^ r ≤ b / 2 * S.gaussianLogScale t := by
    have hh := mul_le_mul_of_nonneg_right hsmall.le hL₀.le
    have hrpow : S.gaussianLogScale t ^ (r - 1) * S.gaussianLogScale t = S.gaussianLogScale t ^ r := by
      calc
        _ = S.gaussianLogScale t ^ (r - 1) * S.gaussianLogScale t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hL₀]; congr 1; ring
    simpa only [mul_assoc, hrpow] using hh
  have hbnd : Real.exp (C * S.gaussianLogScale t ^ r) * S.gamma t ^ b ≤
      S.gamma t ^ (b / 2) * Real.exp (b / 2) := by
    rw [Real.rpow_def_of_pos hγ, Real.rpow_def_of_pos hγ, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog : Real.log (S.gamma t) = 1 - S.gaussianLogScale t := by
      dsimp [gaussianLogScale]
      rw [Real.log_inv]
      ring
    rw [hlog]
    nlinarith only [he]
  have hh := mul_le_mul_of_nonneg_left hbnd (Real.rpow_nonneg hL₀.le a)
  convert hh using 1 <;> ring

end CollisionTail.ScaleData
