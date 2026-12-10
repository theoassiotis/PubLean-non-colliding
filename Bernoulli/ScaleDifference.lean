module
public import Bernoulli.ShiftedScales

/-! Quantitative comparison of scales with identical spatial data. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology NNReal
namespace CollisionTail
namespace ScaleData

theorem centre_difference {T : Type} (S R : ScaleData T)
    (hΛ : R.cesaro.Λ = S.cesaro.Λ) (t : T) :
    |(R.centre t : ℝ) - S.centre t| ≤ |R.mean t - S.mean t| / S.cesaro.Λ + 1 := by
  have hR := R.centre_rounding t
  have hS := S.centre_rounding t
  have he : R.centreReal t - S.centreReal t = (R.mean t - S.mean t) / S.cesaro.Λ := by
    simp only [centreReal, hΛ]
    ring
  have hh := abs_add_three ((R.centre t : ℝ) - R.centreReal t)
    (R.centreReal t - S.centreReal t) (S.centreReal t - (S.centre t : ℝ))
  rw [sub_add_sub_cancel, sub_add_sub_cancel, he, abs_div, abs_of_pos S.cesaro.Λ_pos, abs_sub_comm (S.centreReal t)] at hh
  linarith

theorem variance_difference {T : Type} (S R : ScaleData T)
    (hE : R.spatial = S.spatial) (hΛ : R.cesaro.Λ = S.cesaro.Λ) (t : T) :
    |R.variance t - S.variance t| ≤ S.spatial.bounds.L⁻¹ ^ 2 *
      (|R.mean t - S.mean t| / S.cesaro.Λ + 1) + |R.correction t - S.correction t| := by
  have hp := PrefixBounds.abs_difference (fun k => (S.spatial.rate k)⁻¹ ^ 2)
    (S.spatial.bounds.L⁻¹ ^ 2)
    (fun k => ⟨sq_nonneg _, pow_le_pow_left₀ (inv_nonneg.mpr (S.spatial.rate_pos k).le)
      (S.spatial.reciprocal_bounds k).2 2⟩) (R.centre t) (S.centre t)
  have hc := mul_le_mul_of_nonneg_left (S.centre_difference R hΛ t) (sq_nonneg S.spatial.bounds.L⁻¹)
  have hh := abs_sub (R.spatial.secondSum (R.centre t) - S.spatial.secondSum (S.centre t))
    (R.correction t - S.correction t)
  have hid : R.variance t - S.variance t =
      (R.spatial.secondSum (R.centre t) - S.spatial.secondSum (S.centre t)) -
        (R.correction t - S.correction t) := by unfold variance; ring
  rw [hid]
  apply hh.trans
  rw [hE]
  change |PrefixBounds.sum (fun k => (S.spatial.rate k)⁻¹ ^ 2) (R.centre t) -
    PrefixBounds.sum (fun k => (S.spatial.rate k)⁻¹ ^ 2) (S.centre t)| + _ ≤ _
  linarith

end ScaleData

theorem nonneg_ratio_error (a b D : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hd : |b ^ 2 - a ^ 2| ≤ D) : |b / a - 1| ≤ D / a ^ 2 := by
  have he : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
  have hh : |b - a| * (b + a) ≤ D := by
    rw [← abs_of_pos (by linarith : 0 < b + a), ← abs_mul, he]
    exact hd
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  have hid : |b / a - 1| * a ^ 2 = |b - a| * a := by
    have hdiv : b / a - 1 = (b - a) / a := by field_simp
    rw [hdiv]
    rw [abs_div, abs_of_pos ha]
    field_simp
  rw [hid]
  nlinarith [abs_nonneg (b - a)]

theorem ratio_tendsto_one_of_squared_error {T : Type} [SemilatticeSup T] [Nonempty T]
    (a b : T → ℝ) (D : ℝ) (ha : Tendsto a atTop atTop)
    (hb : ∀ᶠ t in atTop, 0 ≤ b t) (hD : ∀ᶠ t in atTop, |b t ^ 2 - a t ^ 2| ≤ D) :
    Tendsto (fun t => b t / a t) atTop (𝓝 1) := by
  have hlim : Tendsto (fun t => D / a t ^ 2) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp ha)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T₀, h₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  obtain ⟨T₁, h₁⟩ := eventually_atTop.mp (hb.and hD |>.and (ha.eventually_gt_atTop 0))
  refine ⟨T₀ ⊔ T₁, fun t ht => ?_⟩
  obtain ⟨⟨hbt, hdt⟩, hat⟩ := h₁ t (le_sup_right.trans ht)
  rw [Real.dist_eq]
  exact (nonneg_ratio_error _ _ D hat hbt hdt).trans_lt (h₀ t (le_sup_left.trans ht))

end CollisionTail
