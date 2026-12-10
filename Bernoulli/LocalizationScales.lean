module
public import Bernoulli.RhoMarkov

/-! The intrinsic localization scale gamma*Sigma^2 and its integer boundaries. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter
open scoped Topology
namespace CollisionTail.ScaleData

theorem gamma_lower_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, S.sigma t ^ (-(1 / 2 : ℝ)) ≤ S.gamma t := by
  have hs := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (S.sigma_tendsto hm)
  obtain ⟨T₀, hT⟩ := eventually_atTop.mp (hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  filter_upwards [eventually_ge_atTop T₀] with t ht
  have hb : BddAbove ((fun s => S.sigma s ^ (-(1 / 2 : ℝ))) '' Ici t) :=
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (hT s (ht.trans hs)).le⟩
  exact (le_csSup hb ⟨t, le_rfl, rfl⟩).trans (le_max_right _ _)

theorem gamma_sq_sigma_sq_eventually {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) :
    ∀ᶠ t in atTop, S.sigma t ≤ S.gamma t ^ 2 * S.sigma t ^ 2 := by
  filter_upwards [S.gamma_lower_eventually hm, S.sigma_pos_eventually hm] with t hg hσ
  have hpow : (S.sigma t ^ (-(1 / 2 : ℝ))) ^ 2 = (S.sigma t)⁻¹ := by
    rw [← Real.rpow_mul_natCast hσ.le]
    norm_num [Real.rpow_neg_one]
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg hσ.le _) hg 2) (sq_nonneg (S.sigma t))
  rw [hpow] at hh
  have he : (S.sigma t)⁻¹ * S.sigma t ^ 2 = S.sigma t := by field_simp
  rwa [he] at hh

noncomputable def intrinsicWidth {T : Type} [Preorder T] (S : ScaleData T) (t : T) : ℝ :=
  S.gamma t * S.sigma t ^ 2

theorem intrinsicWidth_tendsto {T : Type} [SemilatticeSup T] [Nonempty T]
    (S : ScaleData T) (hm : Tendsto S.mean atTop atTop) : Tendsto S.intrinsicWidth atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro B
  filter_upwards [S.gamma_sq_sigma_sq_eventually hm, S.gamma_pos_eventually hm,
    S.gamma_lt_one_eventually hm, (S.sigma_tendsto hm).eventually (eventually_ge_atTop B)] with t h hγ hγ₁ hσ
  have hh : S.gamma t ^ 2 ≤ S.gamma t := by nlinarith
  exact hσ.trans (h.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg (S.sigma t))))

noncomputable def upperBoundary {T : Type} [Preorder T] (S : ScaleData T) (κ : ℝ) (t : T) : ℕ :=
  ⌈(S.centre t : ℝ) + κ * S.intrinsicWidth t⌉₊
noncomputable def lowerBoundary {T : Type} [Preorder T] (S : ScaleData T) (κ : ℝ) (t : T) : ℕ :=
  ⌊(S.centre t : ℝ) - κ * S.intrinsicWidth t⌋₊

theorem boundary_rounding {T : Type} [Preorder T] (S : ScaleData T) (κ : ℝ) (t : T)
    (hκ : 0 < κ) (hv : 1 ≤ S.intrinsicWidth t)
    (hsmall : κ * S.intrinsicWidth t ≤ (S.centre t : ℝ) / 2) :
    κ * S.intrinsicWidth t ≤ (S.upperBoundary κ t : ℝ) - (S.centre t : ℝ) ∧
    κ * S.intrinsicWidth t ≤ (S.centre t : ℝ) - (S.lowerBoundary κ t : ℝ) ∧
    |(S.upperBoundary κ t : ℝ) - (S.centre t : ℝ)| ≤ (κ + 1) * S.intrinsicWidth t ∧
    |(S.lowerBoundary κ t : ℝ) - (S.centre t : ℝ)| ≤ (κ + 1) * S.intrinsicWidth t := by
  have hvpos : 0 < S.intrinsicWidth t := lt_of_lt_of_le zero_lt_one hv
  have hz := Nat.cast_nonneg (α := ℝ) (S.centre t)
  have hu := Nat.le_ceil ((S.centre t : ℝ) + κ * S.intrinsicWidth t)
  have hu' := Nat.ceil_lt_add_one (show 0 ≤ (S.centre t : ℝ) + κ * S.intrinsicWidth t by positivity)
  have hl := Nat.floor_le (show 0 ≤ (S.centre t : ℝ) - κ * S.intrinsicWidth t by linarith)
  have hl' := Nat.lt_floor_add_one ((S.centre t : ℝ) - κ * S.intrinsicWidth t)
  dsimp [upperBoundary, lowerBoundary]
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [abs_of_nonneg (by nlinarith : 0 ≤ (⌈(S.centre t : ℝ) + κ * S.intrinsicWidth t⌉₊ : ℝ) - (S.centre t : ℝ))]
    nlinarith
  · rw [abs_of_nonpos (by nlinarith : (⌊(S.centre t : ℝ) - κ * S.intrinsicWidth t⌋₊ : ℝ) - (S.centre t : ℝ) ≤ 0)]
    nlinarith

end CollisionTail.ScaleData
