module
public import Bernoulli.GaussianWindowIntegral

/-! Exponential endpoint localization is smaller than gamma eventually. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

 theorem ScaleData.exp_le_gamma_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ t in atTop, Real.exp (-c * S.sigma t) ≤ S.gamma t := by
  have hsmall := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp
    (S.sigma_tendsto hm)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hsmall, S.sigma_pos_eventually hm, S.sigma_inv_le_sqrt_gamma_eventually hm,
    S.gamma_pos_eventually hm] with t ht hσ hγ hγpos
  dsimp only [Function.comp_apply] at ht
  rw [Real.rpow_two] at ht
  have he : Real.exp (-c * S.sigma t) ≤ (S.sigma t)⁻¹ ^ 2 := by
    have hh : Real.exp (-c * S.sigma t) ≤ 1 / S.sigma t ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hσ)).mpr (by nlinarith)
    simpa only [one_div, inv_pow] using hh
  apply he.trans
  have hh := pow_le_pow_left₀ (inv_nonneg.mpr hσ.le) hγ 2
  rwa [Real.sq_sqrt hγpos.le] at hh

 theorem GaussianModel.exceptional_probability {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : GaussianModel T) (x : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in atTop,
      (M.law t x).real {m | ¬M.scales.inWindow t m} ≤ B * M.scales.gamma t := by
  obtain ⟨_, c, _, hc, T₀, ht⟩ := M.toLocalizationModel.one_time_localization
  obtain ⟨B, hB, ht⟩ := ht x
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_ge_atTop T₀, M.scales.exp_le_gamma_eventually M.mean_tendsto c hc]
    with t ht₀ hExp
  exact (ht t ht₀).2.trans (mul_le_mul_of_nonneg_left hExp hB.le)

 theorem gaussian_characteristic_normalize (a ρ : ℂ) (u G P : ℝ)
    (hG : ‖ρ - ((Real.exp (u ^ 2 / 2) : ℝ) : ℂ) * a‖ ≤ G) (hP : ‖ρ - 1‖ ≤ P) :
    ‖a - ((Real.exp (-u ^ 2 / 2) : ℝ) : ℂ)‖ ≤ G + P := by
  let e : ℂ := ((Real.exp (u ^ 2 / 2) : ℝ) : ℂ)
  let g : ℂ := ((Real.exp (-u ^ 2 / 2) : ℝ) : ℂ)
  have hge : g * e = 1 := by
    dsimp [g, e]
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have he : -u ^ 2 / 2 + u ^ 2 / 2 = (0 : ℝ) := by ring
    rw [he, Real.exp_zero, Complex.ofReal_one]
  have hg : ‖g‖ ≤ 1 := by
    dsimp [g]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  have he : a - g = g * (e * a - 1) := by
    calc
      _ = (g * e) * a - g := by rw [hge]; ring
      _ = _ := by ring
  have hb : ‖e * a - 1‖ ≤ G + P := by
    have he₁ : e * a - 1 = (e * a - ρ) + (ρ - 1) := by ring
    rw [he₁]
    have h₁ : ‖e * a - ρ‖ ≤ G := by simpa only [norm_sub_rev] using hG
    exact (norm_add_le _ _).trans (add_le_add h₁ hP)
  rw [he, norm_mul]
  exact (mul_le_mul hg hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end CollisionTail
