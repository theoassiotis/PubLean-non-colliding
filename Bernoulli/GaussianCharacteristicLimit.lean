module
public import Bernoulli.GaussianCharacteristicBound

/-! The complete scalar compact-frequency estimate (192), for the actual
endpoint laws in both time regimes. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail
namespace GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

 theorem fixed_frequency_admissible (H A d R : ℝ) (hd : 0 < d) :
    ∀ᶠ t in atTop,
      R / M.scales.sigma t ≤ 1 ∧ R / M.scales.sigma t < M.scales.spatial.bounds.Rtwo ∧
      2 * R ^ 2 ≤ M.scales.spatial.bounds.momentRadius * M.scales.spatial.bounds.L * Real.sqrt d * M.scales.sigma t ∧
      H * R ^ 3 / M.scales.sigma t + R ^ 2 / 2 * A * Real.sqrt (M.scales.gamma t) ≤ 1 := by
  have hi : Tendsto (fun t => (M.scales.sigma t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (M.scales.sigma_tendsto M.mean_tendsto)
  have h₁ : Tendsto (fun t => R / M.scales.sigma t) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using hi.const_mul R
  have h₂ : Tendsto (fun t => 2 * R ^ 2 / M.scales.sigma t) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv] using hi.const_mul (2 * R ^ 2)
  have h₃ : Tendsto (fun t => H * R ^ 3 / M.scales.sigma t + R ^ 2 / 2 * A * Real.sqrt (M.scales.gamma t)) atTop (𝓝 0) := by
    convert! (hi.const_mul (H * R ^ 3)).add ((M.scales.sqrt_gamma_tendsto_zero M.mean_tendsto).const_mul (R ^ 2 / 2 * A)) using 1;
      simp only [mul_zero, zero_add, div_eq_mul_inv]
  have hc : 0 < M.scales.spatial.bounds.momentRadius * M.scales.spatial.bounds.L * Real.sqrt d := by
    exact mul_pos (mul_pos M.scales.spatial.bounds.momentRadius_pos M.scales.spatial.bounds.L_pos) (Real.sqrt_pos.mpr hd)
  filter_upwards [h₁.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    h₁.eventually (gt_mem_nhds M.scales.spatial.bounds.Rtwo_pos),
    h₂.eventually (gt_mem_nhds hc), h₃.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    M.scales.sigma_pos_eventually M.mean_tendsto] with t h₁ h₂ h₃ h₄ hσ
  exact ⟨h₁.le, h₂, ((div_le_iff₀ hσ).mp h₃.le), h₄.le⟩

/-- Equation (192), uniformly for every frequency in the fixed compact interval. -/
 theorem characteristic_compact (x : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ u : ℝ, |u| ≤ R →
      ‖M.characteristic t x u - ((Real.exp (-u ^ 2 / 2) : ℝ) : ℂ)‖ ≤ C * Real.sqrt (M.scales.gamma t) := by
  obtain ⟨H, A, d, C, Z, Q, B, _, _, hd, hC, hZ, _, hB, ht⟩ := M.characteristic_bound x
  let K := C * Real.exp (R ^ 2 / 2 + 1) * R ^ 3 + Z * Real.exp (Q * R ^ 2) +
    B * (1 + Real.exp (R ^ 2 / 2)) + rhoErrorConstant M.scales.spatial.bounds.L x * R
  have hK : 0 < K := by
    have hρ := rhoErrorConstant_nonneg M.scales.spatial.bounds.L M.scales.spatial.bounds.L_pos x
    have hR₀ : 0 < R := by linarith
    dsimp [K]
    positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [ht, M.fixed_frequency_admissible H A d R hd] with t ht ha u hu
  exact ht R hR ha.1 ha.2.1 ha.2.2.1 ha.2.2.2 u hu

end GaussianModel

 theorem Spatial.one_particle_characteristic_bound (E : Spatial) (C : Cesaro E.rate)
    (x : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, |u| ≤ R →
      ‖(E.gaussianModel C).characteristic t x u - ((Real.exp (-u ^ 2 / 2) : ℝ) : ℂ)‖ ≤
        K * Real.sqrt ((E.scales C).gamma t) :=
  (E.gaussianModel C).characteristic_compact x R hR

 theorem Discrete.one_particle_characteristic_bound (E : Discrete) (C : Cesaro E.rate)
    (x : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℕ in atTop, ∀ u : ℝ, |u| ≤ R →
      ‖(E.gaussianModel C).characteristic t x u - ((Real.exp (-u ^ 2 / 2) : ℝ) : ℂ)‖ ≤
        K * Real.sqrt ((E.scales C).gamma t) :=
  (E.gaussianModel C).characteristic_compact x R hR

end CollisionTail
