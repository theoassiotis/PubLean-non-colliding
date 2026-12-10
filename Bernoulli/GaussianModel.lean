module
public import Bernoulli.GaussianTestIntegrability

/-! Shared, concretely instantiated inputs for the quantitative Gaussian
argument. The fields concern actual laws and deterministic scales. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

structure GaussianModel (T : Type) [SemilatticeSup T] [Nonempty T]
    extends CharacteristicModel T where
  moment : InverseRateMomentModel T
  moment_spatial : moment.spatial = scales.spatial
  moment_clock : moment.clock = clock
  moment_law : moment.law = law
  moment_slope : ∀ t m, moment.slope t m = scales.slope t m
  stationary : StationaryProperties scales family.phase
  linear_lower : ∃ d : ℝ, 0 < d ∧ ∀ᶠ t in atTop, d * (1 + clock t) ≤ scales.sigma t ^ 2
  temporal_sq : ∃ D : ℝ, 0 ≤ D ∧ ∀ t u,
    ‖(spectral t (imaginarySpectral u (scales.sigma t)))⁻¹‖ ^ 2 ≤
      Real.exp (D * (1 + clock t) * u ^ 2 / scales.sigma t ^ 2)

noncomputable def Spatial.gaussianModel (E : Spatial) (C : Cesaro E.rate) : GaussianModel ℝ≥0 where
  toCharacteristicModel := E.characteristicModel C
  moment := E.momentModel
  moment_spatial := rfl
  moment_clock := rfl
  moment_law := rfl
  moment_slope := fun _ _ => rfl
  stationary := E.proposition_2_4 C
  linear_lower := by
    apply one_add_clock_lower (fun t : ℝ≥0 => (t : ℝ)) (E.scales C).sigma (E.mean_tendsto C)
    obtain ⟨d, _, hd, _, ht⟩ := E.sigma_sq_linear C
    exact ⟨d, hd, ht.mono fun _ h => h.1⟩
  temporal_sq := by
    refine ⟨0, le_rfl, ?_⟩
    intro t u
    change ‖(Complex.exp (-(t : ℂ) * imaginarySpectral u ((E.scales C).sigma t)))⁻¹‖ ^ 2 ≤ _
    rw [norm_inv, Complex.norm_exp]
    simp [Complex.mul_re, imaginarySpectral_re]

noncomputable def Discrete.gaussianModel (E : Discrete) (C : Cesaro E.rate) : GaussianModel ℕ where
  toCharacteristicModel := E.characteristicModel C
  moment := E.momentModel
  moment_spatial := rfl
  moment_clock := rfl
  moment_law := rfl
  moment_slope := fun _ _ => rfl
  stationary := E.proposition_2_4 C
  linear_lower := by
    apply one_add_clock_lower (fun t : ℕ => (t : ℝ)) (E.scales C).sigma tendsto_natCast_atTop_atTop
    obtain ⟨d, _, hd, _, ht⟩ := E.sigma_sq_linear C
    exact ⟨d, hd, ht.mono fun _ h => h.1⟩
  temporal_sq := by
    refine ⟨E.bounds.U ^ 2, sq_nonneg _, ?_⟩
    intro t u
    change ‖(Mixed.spectralProduct E.toMixed 0 t (imaginarySpectral u ((E.scales C).sigma t)))⁻¹‖ ^ 2 ≤
      Real.exp (E.bounds.U ^ 2 * (1 + (t : ℝ)) * u ^ 2 / (E.scales C).sigma t ^ 2)
    apply (E.spectral_inverse_sq_bound t u _).trans
    apply Real.exp_le_exp.mpr
    have hh := div_nonneg (mul_nonneg (sq_nonneg E.bounds.U) (sq_nonneg u)) (sq_nonneg ((E.scales C).sigma t))
    have he : E.bounds.U ^ 2 * (1 + (t : ℝ)) * u ^ 2 / (E.scales C).sigma t ^ 2 =
        E.bounds.U ^ 2 * (t : ℝ) * u ^ 2 / (E.scales C).sigma t ^ 2 + E.bounds.U ^ 2 * u ^ 2 / (E.scales C).sigma t ^ 2 := by ring
    rw [he]
    linarith

namespace GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

 theorem normalized_slope_moments (x : ℕ) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      Integrable (fun m => |M.scales.slope t m / M.scales.sigma t| ^ p) (M.law t x) ∧
      (∫ m, |M.scales.slope t m / M.scales.sigma t| ^ p ∂M.law t x) ≤ C := by
  obtain ⟨d, hd, ht⟩ := M.linear_lower
  obtain ⟨C, hC, hc⟩ := M.moment.normalized_moments x (p : ℝ) (by exact_mod_cast hp)
  let K := 2 / (M.scales.spatial.bounds.momentRadius * Real.sqrt d)
  have hK : 0 < K := by dsimp [K]; exact div_pos (by norm_num) (mul_pos M.scales.spatial.bounds.momentRadius_pos (Real.sqrt_pos.mpr hd))
  refine ⟨K ^ p * C, mul_pos (pow_pos hK _) hC, ?_⟩
  filter_upwards [ht, M.scales.sigma_pos_eventually M.mean_tendsto] with t ht hσ
  have hT : 0 < 1 + M.clock t := by rw [← M.moment_clock]; linarith [M.moment.clock_nonneg t]
  have hsT := Real.sqrt_pos.mpr hT
  have hsd := Real.sqrt_pos.mpr hd
  have hslo : Real.sqrt d * Real.sqrt (1 + M.clock t) ≤ M.scales.sigma t := by
    have hh := Real.sqrt_le_sqrt ht
    rwa [Real.sqrt_mul hd.le, Real.sqrt_sq_eq_abs, abs_of_pos hσ] at hh
  have hb (m : ℕ) : |M.scales.slope t m / M.scales.sigma t| ≤ K * M.moment.normalizedSlope t m := by
    rw [abs_div, abs_of_pos hσ]
    calc
      _ ≤ |M.scales.slope t m| / (Real.sqrt d * Real.sqrt (1 + M.clock t)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hsd hsT) hslo
      _ = _ := by
        unfold InverseRateMomentModel.normalizedSlope K
        rw [M.moment_slope, M.moment_clock, M.moment_spatial]
        have hδ := M.scales.spatial.bounds.momentRadius_pos
        field_simp
  have hbP (m : ℕ) : |M.scales.slope t m / M.scales.sigma t| ^ p ≤ K ^ p * (M.moment.normalizedSlope t m) ^ p := by
    simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb m) p
  have hi : Integrable (fun m => (M.moment.normalizedSlope t m) ^ p) (M.law t x) := by
    simpa only [Real.rpow_natCast, M.moment_law] using (hc t).1
  have hiB := hi.const_mul (K ^ p)
  have hiP : Integrable (fun m => |M.scales.slope t m / M.scales.sigma t| ^ p) (M.law t x) :=
    hiB.mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun m => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg (M.scales.slope t m / M.scales.sigma t)) p)] using hbP m)
  refine ⟨hiP, (integral_mono hiP hiB hbP).trans ?_⟩
  rw [integral_const_mul]
  have hh : (∫ m, (M.moment.normalizedSlope t m) ^ p ∂M.law t x) ≤ C := by
    simpa only [Real.rpow_natCast, M.moment_law] using (hc t).2
  exact mul_le_mul_of_nonneg_left hh (pow_nonneg hK.le _)

 theorem weight_square_moment (x : ℕ) :
    ∃ d D C : ℝ, 0 < d ∧ 0 ≤ D ∧ 0 < C ∧ ∀ᶠ t in atTop,
      ∀ u : ℝ, 2 * u ^ 2 ≤ M.scales.spatial.bounds.momentRadius * M.scales.spatial.bounds.L * Real.sqrt d * M.scales.sigma t →
      Integrable (fun m => ‖M.weight t (imaginarySpectral u (M.scales.sigma t)) m‖ ^ 2) (M.law t x) ∧
      (∫ m, ‖M.weight t (imaginarySpectral u (M.scales.sigma t)) m‖ ^ 2 ∂M.law t x) ≤
        C * Real.exp (((M.moment.B / M.scales.spatial.bounds.L + D) / d) * u ^ 2) := by
  obtain ⟨d, hd, ht⟩ := M.linear_lower
  obtain ⟨D, hD, htem⟩ := M.temporal_sq
  obtain ⟨C, hC, hc⟩ := M.moment.imaginary_square_moment x d D hd hD
  refine ⟨d, D, C, hd, hD, hC, ?_⟩
  filter_upwards [ht, M.scales.sigma_pos_eventually M.mean_tendsto] with t ht hσ u hu
  have hh := hc t (M.scales.sigma t) u (M.spectral t (imaginarySpectral u (M.scales.sigma t)))⁻¹ hσ
    (by simpa only [M.moment_clock] using ht) (by simpa only [M.moment_spatial] using hu)
    (by simpa only [M.moment_clock] using htem t u)
  simpa only [CharacteristicModel.weight, M.moment_spatial, M.moment_law, div_eq_mul_inv] using hh

end GaussianModel
end CollisionTail
