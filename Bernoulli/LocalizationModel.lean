module
public import Bernoulli.LocalizationTaylor

/-! The localization argument uses the actual endpoint laws and the already
proved eigenfunction identity, in both time regimes. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

theorem Bounds.small_in_spectralDisk (b : Bounds) {w : ℂ} (hw : ‖w‖ < b.Rminus) :
    ‖w - (b.L : ℂ)‖ < b.L + b.U⁻¹ := by
  have hh := norm_sub_le w (b.L : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos b.L_pos] at hh
  have hR : b.Rminus ≤ b.U⁻¹ := min_le_right _ _
  linarith

structure LocalizationModel (T : Type) [SemilatticeSup T] [Nonempty T] where
  scales : ScaleData T
  clock : T → ℝ
  family : PhaseFamily scales clock
  properties : PhaseProperties scales family.phase
  mean_tendsto : Tendsto scales.mean atTop atTop
  phase_zero : ∀ t m, family.phase t m 0 = 0
  law : T → ℕ → Measure ℕ
  probability : ∀ t x, IsProbabilityMeasure (law t x)
  spectral : T → ℂ → ℂ
  integrable_rho : ∀ t x (w : ℝ), |w| < scales.spatial.bounds.Rminus →
    Integrable (fun m => rho scales.spatial.rate m (w : ℂ)) (law t x)
  eigenfunction : ∀ t x (w : ℝ), |w| < scales.spatial.bounds.Rminus →
    (∫ m, rho scales.spatial.rate m (w : ℂ) ∂law t x) =
      rho scales.spatial.rate x (w : ℂ) * spectral t (w : ℂ)
  phase_exp : ∀ t m (w : ℝ), |w| < scales.spatial.bounds.Rminus →
    Complex.exp (family.phase t m (w : ℂ)) = spectral t (w : ℂ) / rho scales.spatial.rate (m + 1) (w : ℂ)

noncomputable def Spatial.localizationModel (E : Spatial) (C : Cesaro E.rate) : LocalizationModel ℝ≥0 where
  scales := E.scales C
  clock := fun t => (t : ℝ)
  family := E.phaseFamily C
  properties := E.proposition_2_3 C
  mean_tendsto := E.mean_tendsto C
  phase_zero := E.phase_zero
  law := PureBirth.law E.toPureBirth
  probability := fun t x => PureBirth.law_isProbabilityMeasure E.toPureBirth t x
  spectral := fun t w => Complex.exp (-(t : ℂ) * w)
  integrable_rho := fun t x w _ => PureBirth.rho_integrable E.toPureBirth t x w
  eigenfunction := fun t x w _ => PureBirth.proposition_3_1 E.toPureBirth t x w
  phase_exp := by
    intro t m w hw
    change |w| < E.bounds.Rminus at hw
    exact E.exp_phase t m (by simpa only [mem_ball_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs] using hw)

noncomputable def Discrete.localizationModel (E : Discrete) (C : Cesaro E.rate) : LocalizationModel ℕ where
  scales := E.scales C
  clock := fun t => (t : ℝ)
  family := E.phaseFamily C
  properties := E.proposition_2_3 C
  mean_tendsto := E.meanSum_tendsto
  phase_zero := E.phase_zero
  law := fun t x => (Mixed.endpointLaw E.toMixed 0 t x).toMeasure
  probability := fun _ _ => inferInstance
  spectral := Mixed.spectralProduct E.toMixed 0
  integrable_rho := by
    intro t x w hw
    change |w| < E.bounds.Rminus at hw
    exact Mixed.rho_integrable E.toMixed 0 t x w E.bounds.L E.bounds.B₁ E.bounds.U E.bounds.U_pos
      (fun k => (E.rate_lower k).le) (fun k => (E.rate_upper k).le) (fun k => (E.beta_upper k).le)
      (E.bounds.small_in_spectralDisk (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hw))
  eigenfunction := by
    intro t x w hw
    change |w| < E.bounds.Rminus at hw
    simpa only [Mixed.spectralProduct, Nat.zero_add, Discrete.scales, Discrete.toMixed] using
      Mixed.proposition_3_1 E.toMixed t x w E.bounds.L E.bounds.B₁ E.bounds.U E.bounds.U_pos
        (fun k => (E.rate_lower k).le) (fun k => (E.rate_upper k).le) (fun k => (E.beta_upper k).le)
        (E.bounds.small_in_spectralDisk (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hw))
  phase_exp := by
    intro t m w hw
    change |w| < E.bounds.Rminus at hw
    exact E.exp_phase t m (by simpa only [mem_ball_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs] using hw)

theorem LocalizationModel.phase_quotient {T : Type} [SemilatticeSup T] [Nonempty T]
    (M : LocalizationModel T) (t : T) (x y : ℕ) (w : ℝ) (hw : |w| < M.scales.spatial.bounds.Rminus) :
    (∫ m, rho M.scales.spatial.rate m (w : ℂ) ∂M.law t x) / rho M.scales.spatial.rate y (w : ℂ) =
      (1 - (w : ℂ) / (M.scales.spatial.rate y : ℂ)) * rho M.scales.spatial.rate x (w : ℂ) *
        Complex.exp (M.family.phase t y (w : ℂ)) := by
  have hR : M.scales.spatial.bounds.Rminus ≤ M.scales.spatial.bounds.L := min_le_left _ _
  have hwL : w < M.scales.spatial.bounds.L := (le_abs_self w).trans_lt (hw.trans_le hR)
  have hn (m : ℕ) : rho M.scales.spatial.rate m (w : ℂ) ≠ 0 := by
    rw [rho_ofReal]
    exact Complex.ofReal_ne_zero.mpr (realRho_pos M.scales.spatial m w hwL).ne'
  have hs := hn (y + 1)
  rw [rho_succ] at hs
  have hf := (mul_ne_zero_iff.mp hs).2
  rw [M.eigenfunction t x w hw, M.phase_exp t y w hw, rho_succ]
  field_simp [hn y, hf]

end CollisionTail
