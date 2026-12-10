module
public import Bernoulli.GaussianModel

/-! The Newton comparison integrated under the actual endpoint law. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail
namespace GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

noncomputable def shiftError (t : T) (m : ℕ) : ℝ :=
  |(stationaryShift M.scales M.family.phase t m).re - M.scales.slope t m / M.scales.sigma t|

 theorem shift_error_moment (x : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
    IntegrableOn (M.shiftError t) {m | M.scales.inWindow t m} (M.law t x) ∧
    (∫ m in {m | M.scales.inWindow t m}, M.shiftError t m ∂M.law t x) ≤
      C * Real.sqrt (M.scales.gamma t) := by
  obtain ⟨CA, A, hCA, hA, ht⟩ := M.stationary.shift_slope_error_eventually M.family M.properties M.mean_tendsto
  obtain ⟨C₁, hC₁, ht₁⟩ := M.normalized_slope_moments x 1 (by norm_num)
  obtain ⟨C₂, hC₂, ht₂⟩ := M.normalized_slope_moments x 2 (by norm_num)
  refine ⟨4 * CA * C₂ + 2 * A * C₁, by positivity, ?_⟩
  filter_upwards [ht, ht₁, ht₂, M.scales.sigma_pos_eventually M.mean_tendsto,
    M.scales.sigma_inv_le_sqrt_gamma_eventually M.mean_tendsto] with t ht ht₁ ht₂ hσ hγ
  simp only [pow_one] at ht₁
  let W := {m : ℕ | M.scales.inWindow t m}
  have hW : MeasurableSet W := (Set.to_countable W).measurableSet
  let f (m : ℕ) : ℝ := 4 * CA / M.scales.sigma t * |M.scales.slope t m / M.scales.sigma t| ^ 2 +
    2 * A * Real.sqrt (M.scales.gamma t) * |M.scales.slope t m / M.scales.sigma t|
  have hiF : Integrable f (M.law t x) := by
    convert! (ht₂.1.const_mul (4 * CA / M.scales.sigma t)).add
      (ht₁.1.const_mul (2 * A * Real.sqrt (M.scales.gamma t))) using 1
  have hb (m : ℕ) : W.indicator (M.shiftError t) m ≤ f m := by
    by_cases hm : m ∈ W
    · rw [Set.indicator_of_mem hm]
      have hh := ht m hm
      change M.shiftError t m ≤ _ at hh
      apply hh.trans_eq
      dsimp [f]
      rw [abs_div, abs_of_pos hσ]
      field_simp
    · rw [Set.indicator_of_notMem hm]
      dsimp [f]
      positivity
  have hiErr : Integrable (W.indicator (M.shiftError t)) (M.law t x) :=
    hiF.mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun m => by
      have hn : 0 ≤ W.indicator (M.shiftError t) m := Set.indicator_nonneg (fun m _ => abs_nonneg _) _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb m)
  refine ⟨(integrable_indicator_iff hW).mp hiErr, ?_⟩
  have hInt := integral_mono hiErr hiF hb
  rw [integral_indicator hW] at hInt
  apply hInt.trans
  dsimp [f]
  rw [integral_add (ht₂.1.const_mul _) (ht₁.1.const_mul _), integral_const_mul, integral_const_mul]
  have h₁ := mul_le_mul_of_nonneg_left ht₂.2 (show 0 ≤ 4 * CA / M.scales.sigma t by positivity)
  have h₂ := mul_le_mul_of_nonneg_left ht₁.2 (show 0 ≤ 2 * A * Real.sqrt (M.scales.gamma t) by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hγ (show 0 ≤ 4 * CA * C₂ by positivity)
  simp only [div_eq_mul_inv] at *
  nlinarith

end GaussianModel
end CollisionTail
