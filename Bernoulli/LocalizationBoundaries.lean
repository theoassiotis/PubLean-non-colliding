module
public import Bernoulli.LocalizationScales

/-! Uniform signed slopes at the two integer boundaries, (150)--(162). -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology
namespace CollisionTail

structure LocalizationBoundaryCertificate {T : Type} [Preorder T] (S : ScaleData T)
    (t : T) (κ A : ℝ) : Prop where
  gamma_pos : 0 < S.gamma t
  sigma_pos : 0 < S.sigma t
  width_large : 1 ≤ S.intrinsicWidth t
  lower_nonneg : 0 ≤ (S.centre t : ℝ) - κ * S.intrinsicWidth t
  upper_window : S.inWindow t (S.upperBoundary κ t)
  lower_window : S.inWindow t (S.lowerBoundary κ t)
  upper_displacement : κ * S.intrinsicWidth t ≤ (S.upperBoundary κ t : ℝ) - (S.centre t : ℝ)
  lower_displacement : κ * S.intrinsicWidth t ≤ (S.centre t : ℝ) - (S.lowerBoundary κ t : ℝ)
  upper_slope : A * S.gamma t * S.sigma t ^ 2 ≤ S.slope t (S.upperBoundary κ t)
  lower_slope : S.slope t (S.lowerBoundary κ t) ≤ -A * S.gamma t * S.sigma t ^ 2
  wider_window : κ * S.gamma t ≤ Real.sqrt (S.gamma t)

theorem localization_boundaries {T : Type} [SemilatticeSup T] [Nonempty T]
    {S : ScaleData T} {phase : T → ℕ → ℂ → ℂ} (P : PhaseProperties S phase)
    (hm : Tendsto S.mean atTop atTop) :
    ∃ κ A : ℝ, 0 < κ ∧ 0 < A ∧ ∀ᶠ t in atTop, LocalizationBoundaryCertificate S t κ A := by
  obtain ⟨C₁, C₂, _, _, _, hC₁, hC₂, _, _, _, hcentre, _, _, _⟩ := P.uniform_estimates
  let A := 2 * C₂ + 1
  let κ := 4 * S.spatial.bounds.B₁ * A
  have hA : 0 < A := by dsimp [A]; positivity
  have hB := S.spatial.bounds.B₁_pos
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hkγ := (S.gamma_tendsto_zero hm).eventually
    (gt_mem_nhds (div_pos hC₁ (show 0 < 2 * κ by positivity)))
  have hroot := (S.sqrt_gamma_tendsto_zero hm).eventually
    (gt_mem_nhds (inv_pos.mpr (show 0 < κ + 1 by positivity)))
  have hv := (S.intrinsicWidth_tendsto hm).eventually (eventually_ge_atTop 1)
  have hcst := ((S.intrinsicWidth_tendsto hm).const_mul_atTop hA).eventually
    (eventually_ge_atTop (3 * S.cesaro.Λ / 2))
  refine ⟨κ, A, hκ, hA, ?_⟩
  filter_upwards [hcentre, hkγ, hroot, hv, hcst, S.gamma_pos_eventually hm,
    S.sigma_pos_eventually hm, S.slope_bounds_eventually hm] with t hz hk hg hv hc hγ hσ hs
  have hsmall : κ * S.intrinsicWidth t ≤ (S.centre t : ℝ) / 2 := by
    have hh := (lt_div_iff₀ (show 0 < 2 * κ by positivity)).mp hk
    have hm := mul_le_mul_of_nonneg_right hh.le (sq_nonneg (S.sigma t))
    dsimp [ScaleData.intrinsicWidth]
    nlinarith only [hm, hz.1]
  obtain ⟨hu, hl, huabs, hlabs⟩ := S.boundary_rounding κ t hκ hv hsmall
  have hγsmall : (κ + 1) * S.gamma t ≤ Real.sqrt (S.gamma t) := by
    have hh := mul_le_mul_of_nonneg_left hg.le (show 0 ≤ κ + 1 by positivity)
    rw [mul_inv_cancel₀ (show κ + 1 ≠ 0 by positivity)] at hh
    have hm := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (S.gamma t))
    simpa only [mul_assoc, Real.mul_self_sqrt hγ.le, one_mul] using hm
  have hwide := mul_le_mul_of_nonneg_right hγsmall (sq_nonneg (S.sigma t))
  have hupperwin : S.inWindow t (S.upperBoundary κ t) := huabs.trans (by simpa only [ScaleData.intrinsicWidth, mul_assoc] using hwide)
  have hlowerwin : S.inWindow t (S.lowerBoundary κ t) := hlabs.trans (by simpa only [ScaleData.intrinsicWidth, mul_assoc] using hwide)
  have hup : S.centre t ≤ S.upperBoundary κ t := by
    have hp : 0 < κ * S.intrinsicWidth t := mul_pos hκ (lt_of_lt_of_le zero_lt_one hv)
    exact_mod_cast (show (S.centre t : ℝ) ≤ (S.upperBoundary κ t : ℝ) by linarith)
  have hlo : ¬S.centre t ≤ S.lowerBoundary κ t := by
    have hp : 0 < κ * S.intrinsicWidth t := mul_pos hκ (lt_of_lt_of_le zero_lt_one hv)
    have hh : (S.lowerBoundary κ t : ℝ) < (S.centre t : ℝ) := by linarith
    exact not_le.mpr (by exact_mod_cast hh)
  have hsu := (hs (S.upperBoundary κ t)).1
  have hsl := (hs (S.lowerBoundary κ t)).2
  simp only [ScaleData.lowerSlope, ite_eq_left hup] at hsu
  simp only [ScaleData.upperSlope, ite_eq_right hlo] at hsl
  have hce := mul_le_mul_of_nonneg_left hz.2 hγ.le
  have hdisp₁ := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hB.le)
  have hdisp₂ := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hB.le)
  have hcoef : S.spatial.bounds.B₁⁻¹ * κ = 4 * A := by dsimp [κ]; field_simp
  have hsu' : A * S.gamma t * S.sigma t ^ 2 ≤ S.slope t (S.upperBoundary κ t) := by
    dsimp [ScaleData.intrinsicWidth] at hc hdisp₁
    have he : S.spatial.bounds.B₁⁻¹ * (κ * (S.gamma t * S.sigma t ^ 2)) = 4 * A * S.gamma t * S.sigma t ^ 2 := by rw [← mul_assoc, hcoef]; ring
    rw [he] at hdisp₁
    dsimp only [A] at hc hdisp₁ ⊢
    nlinarith only [hsu, hce, hdisp₁, hc, hC₂, hγ, hσ]
  have hsl' : S.slope t (S.lowerBoundary κ t) ≤ -A * S.gamma t * S.sigma t ^ 2 := by
    dsimp [ScaleData.intrinsicWidth] at hc hdisp₂
    have he : S.spatial.bounds.B₁⁻¹ * (κ * (S.gamma t * S.sigma t ^ 2)) = 4 * A * S.gamma t * S.sigma t ^ 2 := by rw [← mul_assoc, hcoef]; ring
    rw [he] at hdisp₂
    dsimp only [A] at hc hdisp₂ ⊢
    nlinarith only [hsl, hce, hdisp₂, hc, hC₂, hγ, hσ]
  exact ⟨hγ, hσ, hv, by linarith only [hsmall, Nat.cast_nonneg (α := ℝ) (S.centre t)],
    hupperwin, hlowerwin, hu, hl, hsu', hsl', by nlinarith only [hγsmall, hγ]⟩

end CollisionTail
