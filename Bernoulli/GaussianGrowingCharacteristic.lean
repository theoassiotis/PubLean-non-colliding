module
public import Bernoulli.GaussianGrowingScales

/-! A characteristic-function estimate on an explicitly growing frequency
window. This is the uniformity needed before quantitative smoothing. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail
namespace GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

 theorem growing_frequency_admissible (H A d : ℝ) (hd : 0 < d) :
    ∀ᶠ t in atTop, let R := M.scales.gaussianFrequency t
      1 ≤ R ∧ R / M.scales.sigma t ≤ 1 ∧ R / M.scales.sigma t < M.scales.spatial.bounds.Rtwo ∧
      2 * R ^ 2 ≤ M.scales.spatial.bounds.momentRadius * M.scales.spatial.bounds.L * Real.sqrt d * M.scales.sigma t ∧
      H * R ^ 3 / M.scales.sigma t + R ^ 2 / 2 * A * Real.sqrt (M.scales.gamma t) ≤ 1 := by
  have h₁ := M.scales.gaussianFrequency_pow_sigma M.mean_tendsto 1
  simp only [pow_one] at h₁
  have h₂ : Tendsto (fun t => 2 * M.scales.gaussianFrequency t ^ 2 / M.scales.sigma t) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using (M.scales.gaussianFrequency_pow_sigma M.mean_tendsto 2).const_mul 2
  have h₃ : Tendsto (fun t => H * M.scales.gaussianFrequency t ^ 3 / M.scales.sigma t +
      M.scales.gaussianFrequency t ^ 2 / 2 * A * Real.sqrt (M.scales.gamma t)) atTop (𝓝 0) := by
    convert! ((M.scales.gaussianFrequency_pow_sigma M.mean_tendsto 3).const_mul H).add
      ((M.scales.gaussianFrequency_sq_sqrt_gamma M.mean_tendsto).const_mul (A / 2)) using 1
    · funext t; ring
    · simp
  have hc : 0 < M.scales.spatial.bounds.momentRadius * M.scales.spatial.bounds.L * Real.sqrt d := by
    exact mul_pos (mul_pos M.scales.spatial.bounds.momentRadius_pos M.scales.spatial.bounds.L_pos) (Real.sqrt_pos.mpr hd)
  filter_upwards [M.scales.gaussianFrequency_one_le M.mean_tendsto,
    h₁.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    h₁.eventually (gt_mem_nhds M.scales.spatial.bounds.Rtwo_pos),
    h₂.eventually (gt_mem_nhds hc), h₃.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    M.scales.sigma_pos_eventually M.mean_tendsto] with t hR h₁ h₂ h₃ h₄ hσ
  exact ⟨hR, h₁.le, h₂, (div_le_iff₀ hσ).mp h₃.le, h₄.le⟩

 theorem growing_prefactor_vanish (C Z Q B K : ℝ) (hQ : 0 ≤ Q) :
    Tendsto (fun t =>
      (C * Real.exp (M.scales.gaussianFrequency t ^ 2 / 2 + 1) * M.scales.gaussianFrequency t ^ 3 +
        Z * Real.exp (Q * M.scales.gaussianFrequency t ^ 2) + B * (1 + Real.exp (M.scales.gaussianFrequency t ^ 2 / 2)) +
        K * M.scales.gaussianFrequency t) * M.scales.gamma t ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  have h₁ := M.scales.logScale_sublinear_exp M.mean_tendsto (5 / 4) (1 / 4) (1 / 2) (5 / 6)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := M.scales.logScale_sublinear_exp M.mean_tendsto 0 (1 / 4) Q (5 / 6)
    (by norm_num) hQ (by norm_num)
  have h₃ := M.scales.gaussianLogScale_power_gamma M.mean_tendsto 0 (1 / 4) (by norm_num)
  have h₄ := M.scales.logScale_sublinear_exp M.mean_tendsto 0 (1 / 4) (1 / 2) (5 / 6)
    (by norm_num) (by norm_num) (by norm_num)
  have h₅ := M.scales.gaussianLogScale_power_gamma M.mean_tendsto (5 / 12) (1 / 4) (by norm_num)
  have ht := (((h₁.const_mul (C * Real.exp 1)).add (h₂.const_mul Z)).add
    ((h₃.add h₄).const_mul B)).add (h₅.const_mul K)
  simp only [mul_zero, zero_add] at ht
  apply ht.congr'
  filter_upwards [M.scales.gaussianLogScale_pos_eventually M.mean_tendsto] with t hL
  have hL₀ : 0 ≤ M.scales.gaussianLogScale t := by linarith
  have hR₂ : M.scales.gaussianFrequency t ^ 2 = M.scales.gaussianLogScale t ^ (5 / 6 : ℝ) := by
    dsimp [ScaleData.gaussianFrequency]
    rw [← Real.rpow_mul_natCast hL₀]
    norm_num
  have hR₃ : M.scales.gaussianFrequency t ^ 3 = M.scales.gaussianLogScale t ^ (5 / 4 : ℝ) := by
    dsimp [ScaleData.gaussianFrequency]
    rw [← Real.rpow_mul_natCast hL₀]
    norm_num
  simp only [hR₂, hR₃, Real.rpow_zero, one_mul, Real.exp_add]
  dsimp [ScaleData.gaussianFrequency]
  have he : M.scales.gaussianLogScale t ^ (5 / 6 : ℝ) / 2 = (1 / 2 : ℝ) * M.scales.gaussianLogScale t ^ (5 / 6 : ℝ) := by ring
  rw [he]
  ring

/-- The compact-frequency error is at most gamma^(1/4) on a frequency window
of radius (1+log(1/gamma))^(5/12), uniformly beyond one deterministic time. -/
 theorem characteristic_growing (x : ℕ) : ∀ᶠ t in atTop, ∀ u : ℝ,
    |u| ≤ M.scales.gaussianFrequency t →
    ‖M.characteristic t x u - ((Real.exp (-u ^ 2 / 2) : ℝ) : ℂ)‖ ≤ M.scales.gamma t ^ (1 / 4 : ℝ) := by
  obtain ⟨H, A, d, C, Z, Q, B, _, _, hd, _, _, hQ, _, ht⟩ := M.characteristic_bound x
  have hp := (M.growing_prefactor_vanish C Z Q B (rhoErrorConstant M.scales.spatial.bounds.L x) hQ.le).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [ht, hp, M.growing_frequency_admissible H A d hd, M.scales.gamma_pos_eventually M.mean_tendsto]
    with t ht hp ha hγ u hu
  have hh := ht _ ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 u hu
  have he : Real.sqrt (M.scales.gamma t) = M.scales.gamma t ^ (1 / 4 : ℝ) * M.scales.gamma t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hγ, Real.sqrt_eq_rpow]
    norm_num
  rw [he] at hh
  apply hh.trans
  have hm := mul_le_mul_of_nonneg_right hp.le (Real.rpow_nonneg hγ.le (1 / 4))
  simpa only [mul_assoc, one_mul] using hm

end GaussianModel
end CollisionTail
