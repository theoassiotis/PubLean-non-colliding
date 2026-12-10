module
public import Bernoulli.ScaleDifference

/-! Lemma 4.1: shifted squared-scale and scale-ratio bounds, with a single
structural constant independent of the temporal shift. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology NNReal
namespace CollisionTail

noncomputable def Bounds.shiftMeanBound (b : Bounds) : ℝ := max 1 (max b.B₂⁻¹ b.U)
noncomputable def Bounds.shiftCorrectionBound (b : Bounds) : ℝ := b.B₂⁻¹ ^ 2 + b.U ^ 2
noncomputable def shiftScaleConstant (E : Spatial) (C : Cesaro E.rate) : ℝ :=
  E.bounds.L⁻¹ ^ 2 * (E.bounds.shiftMeanBound / C.Λ + 1) + E.bounds.shiftCorrectionBound

theorem Bounds.shiftMeanBound_pos (b : Bounds) : 0 < b.shiftMeanBound :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem shiftScaleConstant_pos (E : Spatial) (C : Cesaro E.rate) : 0 < shiftScaleConstant E C := by
  unfold shiftScaleConstant Bounds.shiftCorrectionBound
  have := E.bounds.shiftMeanBound_pos
  have := C.Λ_pos
  have := E.bounds.L_pos
  positivity

theorem Discrete.meanSum_shiftBound (E : Discrete) (r : ℕ) :
    E.meanSum r ≤ E.bounds.shiftMeanBound * r := by
  unfold meanSum
  calc
    _ ≤ ∑ _k ∈ Finset.range r, E.bounds.shiftMeanBound := by
      apply Finset.sum_le_sum
      intro k _
      unfold meanIncrement
      split_ifs
      · exact (E.beta_upper k).le.trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (E.alpha_upper k).le.trans ((le_max_left _ _).trans (le_max_right _ _))
    _ = _ := by simp [mul_comm]

theorem Discrete.correctionSum_abs (E : Discrete) (r : ℕ) :
    |E.correctionSum r| ≤ E.bounds.shiftCorrectionBound * r := by
  unfold correctionSum
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k ∈ Finset.range r, E.bounds.shiftCorrectionBound := by
      apply Finset.sum_le_sum
      intro k _
      have ha := pow_le_pow_left₀ (E.alpha_pos k).le (E.alpha_upper k).le 2
      have hb := pow_le_pow_left₀ (E.beta_pos k).le (E.beta_upper k).le 2
      unfold varianceIncrement Bounds.shiftCorrectionBound
      split_ifs
      · rw [abs_neg, abs_of_nonneg (sq_nonneg (E.beta k))]
        nlinarith [sq_nonneg E.bounds.B₂⁻¹]
      · rw [abs_of_nonneg (sq_nonneg (E.alpha k))]
        nlinarith [sq_nonneg E.bounds.U]
    _ = _ := by simp [mul_comm]

theorem ScaleData.shift_variance_bound {T : Type} (S R : ScaleData T)
    (hE : R.spatial = S.spatial) (hΛ : R.cesaro.Λ = S.cesaro.Λ)
    (t : T) (r : ℝ) (hr : 0 ≤ r)
    (hm : |R.mean t - S.mean t| ≤ S.spatial.bounds.shiftMeanBound * r)
    (hc : |R.correction t - S.correction t| ≤ S.spatial.bounds.shiftCorrectionBound * r) :
    |R.variance t - S.variance t| ≤ shiftScaleConstant S.spatial S.cesaro * (1 + r) := by
  apply (S.variance_difference R hE hΛ t).trans
  have hh := div_le_div_of_nonneg_right hm S.cesaro.Λ_pos.le
  have hh' := mul_le_mul_of_nonneg_left (add_le_add_right hh 1) (sq_nonneg S.spatial.bounds.L⁻¹)
  have hM := S.spatial.bounds.shiftMeanBound_pos
  have hΛp := S.cesaro.Λ_pos
  have hC : 0 ≤ S.spatial.bounds.shiftCorrectionBound := by unfold Bounds.shiftCorrectionBound; positivity
  have hL : 0 ≤ S.spatial.bounds.L⁻¹ ^ 2 := sq_nonneg _
  have hex : 0 ≤ S.spatial.bounds.L⁻¹ ^ 2 * (S.spatial.bounds.shiftMeanBound / S.cesaro.Λ) := by positivity
  have hex' := mul_nonneg hL hr
  unfold shiftScaleConstant
  simp only [div_eq_mul_inv] at *
  nlinarith only [hh', hc, hC, hex, hex']

theorem Spatial.shifted_variance_bound (E : Spatial) (C : Cesaro E.rate) (r s : ℝ≥0) (hrs : r ≤ s) :
    |(E.shiftedScales C r).variance s - (E.scales C).variance s| ≤ shiftScaleConstant E C * (1 + r) := by
  apply (E.scales C).shift_variance_bound (E.shiftedScales C r) rfl rfl s r r.property
  · change |((s - r : ℝ≥0) : ℝ) - (s : ℝ)| ≤ _
    rw [NNReal.coe_sub hrs]
    have hh := mul_le_mul_of_nonneg_right (le_max_left 1 (max E.bounds.B₂⁻¹ E.bounds.U)) r.property
    rw [show (s : ℝ) - r - s = -(r : ℝ) by ring, abs_neg]
    change |(r : ℝ)| ≤ E.bounds.shiftMeanBound * r
    exact (abs_of_nonneg r.property).le.trans (by simpa only [one_mul, Bounds.shiftMeanBound] using! hh)
  · change |(0 : ℝ) - 0| ≤ E.bounds.shiftCorrectionBound * (r : ℝ)
    simp only [sub_self, abs_zero]
    exact mul_nonneg (add_nonneg (sq_nonneg E.bounds.B₂⁻¹) (sq_nonneg E.bounds.U)) r.property

theorem Discrete.shifted_variance_bound (E : Discrete) (C : Cesaro E.rate) (r s : ℕ) (hrs : r ≤ s) :
    |(E.shiftedScales C r).variance s - (E.scales C).variance s| ≤ shiftScaleConstant E.toSpatial C * (1 + r) := by
  apply (E.scales C).shift_variance_bound (E.shiftedScales C r) rfl rfl s r (Nat.cast_nonneg r)
  · rw [E.shifted_mean C r s hrs]
    change |E.meanSum s - E.meanSum r - E.meanSum s| ≤ _
    rw [show E.meanSum s - E.meanSum r - E.meanSum s = -E.meanSum r by ring,
      abs_neg, abs_of_nonneg (E.meanSum_nonneg r)]
    exact E.meanSum_shiftBound r
  · rw [E.shifted_correction C r s hrs]
    change |E.correctionSum s - E.correctionSum r - E.correctionSum s| ≤ _
    rw [show E.correctionSum s - E.correctionSum r - E.correctionSum s = -E.correctionSum r by ring, abs_neg]
    exact E.correctionSum_abs r

/-- The quantitative and limiting conclusions of Lemma 4.1. -/
def ShiftedScaleComparison {T : Type} [SemilatticeSup T] [Nonempty T]
    (S R : ScaleData T) (D : ℝ) : Prop :=
  (∃ T₀ : T, ∀ s > T₀,
    |R.sigma s ^ 2 - S.sigma s ^ 2| ≤ D ∧
    |R.sigma s / S.sigma s - 1| ≤ D / S.sigma s ^ 2) ∧
  Tendsto (fun s => R.sigma s / S.sigma s) atTop (𝓝 1) ∧
  Tendsto R.gamma atTop (𝓝 0) ∧ Tendsto R.psiG atTop (𝓝 0)

theorem ScaleData.shifted_comparison {T : Type} [SemilatticeSup T] [Nonempty T]
    (S R : ScaleData T) (hS : Tendsto S.mean atTop atTop) (hR : Tendsto R.mean atTop atTop)
    (D : ℝ) (hD : ∀ᶠ s in atTop, |R.variance s - S.variance s| ≤ D) :
    ShiftedScaleComparison S R D := by
  have hsquared : ∀ᶠ s in atTop, |R.sigma s ^ 2 - S.sigma s ^ 2| ≤ D := by
    filter_upwards [hD, S.sigma_sq_eventually hS, R.sigma_sq_eventually hR] with s hd hs hr
    simpa only [hs, hr] using hd
  have hboth : ∀ᶠ s in atTop, |R.sigma s ^ 2 - S.sigma s ^ 2| ≤ D ∧
      |R.sigma s / S.sigma s - 1| ≤ D / S.sigma s ^ 2 := by
    filter_upwards [hsquared, S.sigma_pos_eventually hS] with s hd hs
    exact ⟨hd, nonneg_ratio_error _ _ D hs (Real.sqrt_nonneg _) hd⟩
  obtain ⟨T₀, h₀⟩ := eventually_atTop.mp hboth
  exact ⟨⟨T₀, fun s hs => h₀ s hs.le⟩,
    ratio_tendsto_one_of_squared_error S.sigma R.sigma D (S.sigma_tendsto hS)
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) hsquared,
    R.gamma_tendsto_zero hR, R.psiG_tendsto_zero hR⟩

/-- Equations (255)--(256) and both limits, continuous time. The constant
    is independent of the fixed shift; only the threshold may depend on it. -/
theorem Spatial.lemma_4_1_paper (E : Spatial) (C : Cesaro E.rate) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ≥0,
      ShiftedScaleComparison (E.scales C) (E.shiftedScales C r) (K * (1 + r)) := by
  refine ⟨shiftScaleConstant E C, shiftScaleConstant_pos E C, fun r => ?_⟩
  apply (E.scales C).shifted_comparison (E.shiftedScales C r)
    (E.mean_tendsto C) (E.shifted_mean_tendsto C r)
  filter_upwards [eventually_ge_atTop r] with s hs
  exact E.shifted_variance_bound C r s hs

/-- Equations (255)--(256) and both limits, mixed discrete time. The shifted
    environment has exactly the original bounds and spatial Cesaro data. -/
theorem Discrete.lemma_4_1_paper (E : Discrete) (C : Cesaro E.rate) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ,
      ShiftedScaleComparison (E.scales C) (E.shiftedScales C r) (K * (1 + r)) := by
  refine ⟨shiftScaleConstant E.toSpatial C, shiftScaleConstant_pos E.toSpatial C, fun r => ?_⟩
  apply (E.scales C).shifted_comparison (E.shiftedScales C r)
    E.meanSum_tendsto (E.shifted_mean_tendsto C r)
  filter_upwards [eventually_ge_atTop r] with s hs
  exact E.shifted_variance_bound C r s hs

end CollisionTail
