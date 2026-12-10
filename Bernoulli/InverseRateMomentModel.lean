module
public import Bernoulli.SpectralMomentBound

/-! An (A1)-only model of the actual one-particle endpoint laws. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

structure InverseRateMomentModel (T : Type) where
  spatial : Spatial
  clock : T → ℝ
  clock_nonneg : ∀ t, 0 ≤ clock t
  mean : T → ℝ
  mean_nonneg : ∀ t, 0 ≤ mean t
  B : ℝ
  B_pos : 0 < B
  D : ℝ
  D_pos : 0 < D
  mean_le : ∀ t, mean t ≤ B * (1 + clock t)
  law : T → ℕ → Measure ℕ
  probability : ∀ t x, IsProbabilityMeasure (law t x)
  rho_integrable : ∀ t x w, |w| ≤ spatial.bounds.momentRadius →
    Integrable (fun m => rho spatial.rate m (w : ℂ)) (law t x)
  rho_bound : ∀ t x w, |w| ≤ spatial.bounds.momentRadius →
    ‖∫ m, rho spatial.rate m (w : ℂ) ∂law t x‖ ≤
      ‖rho spatial.rate x (w : ℂ)‖ *
        Real.exp (-mean t * w + D * (1 + clock t) * w ^ 2)

noncomputable def Spatial.momentModel (E : Spatial) : InverseRateMomentModel ℝ≥0 where
  spatial := E
  clock := fun t => t
  clock_nonneg := fun t => t.coe_nonneg
  mean := fun t => t
  mean_nonneg := fun t => t.coe_nonneg
  B := 1
  B_pos := by norm_num
  D := 1
  D_pos := by norm_num
  mean_le := by intro t; linarith
  law := PureBirth.law E.toPureBirth
  probability := fun t x => PureBirth.law_isProbabilityMeasure E.toPureBirth t x
  rho_integrable := fun t x w _ => PureBirth.rho_integrable E.toPureBirth t x w
  rho_bound := by
    intro t x w _
    have he := PureBirth.proposition_3_1 E.toPureBirth t x (w : ℂ)
    change (∫ m, rho E.rate m (w : ℂ) ∂PureBirth.law E.toPureBirth t x) = _ at he
    rw [he, norm_mul, Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    nlinarith [mul_nonneg (show 0 ≤ 1 + (t : ℝ) by positivity) (sq_nonneg w)]

noncomputable def Discrete.momentModel (E : Discrete) : InverseRateMomentModel ℕ where
  spatial := E.toSpatial
  clock := fun t => t
  clock_nonneg := fun t => Nat.cast_nonneg t
  mean := E.meanSum
  mean_nonneg := E.meanSum_nonneg
  B := E.bounds.B₂⁻¹ + E.bounds.U
  B_pos := add_pos (inv_pos.mpr E.bounds.B₂_pos) E.bounds.U_pos
  D := 2 * E.bounds.U ^ 2
  D_pos := mul_pos (by norm_num) (sq_pos_of_pos E.bounds.U_pos)
  mean_le := by
    intro t
    exact (E.meanSum_upper t).trans (by nlinarith [E.bounds.U_pos, inv_pos.mpr E.bounds.B₂_pos])
  law := fun t x => (Mixed.endpointLaw E.toMixed 0 t x).toMeasure
  probability := fun _ _ => inferInstance
  rho_integrable := by
    intro t x w hw
    exact Mixed.rho_integrable E.toMixed 0 t x w E.bounds.L E.bounds.B₁ E.bounds.U E.bounds.U_pos
      (fun k => (E.rate_lower k).le) (fun k => (E.rate_upper k).le) (fun k => (E.beta_upper k).le)
      (E.bounds.small_in_spectralDisk (by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hw.trans_lt E.bounds.momentRadius_lt))
  rho_bound := by
    intro t x w hw
    have he := Mixed.proposition_3_1 E.toMixed t x w E.bounds.L E.bounds.B₁ E.bounds.U E.bounds.U_pos
      (fun k => (E.rate_lower k).le) (fun k => (E.rate_upper k).le) (fun k => (E.beta_upper k).le)
      (E.bounds.small_in_spectralDisk (by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hw.trans_lt E.bounds.momentRadius_lt))
    change (∫ m, rho E.rate m (w : ℂ) ∂(Mixed.endpointLaw E.toMixed 0 t x).toMeasure) = _ at he
    rw [he, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hh := E.spectral_norm_bound t w hw
    simp only [Mixed.spectralProduct, Nat.zero_add] at hh
    apply hh.trans
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sq_nonneg E.bounds.U) (sq_nonneg w)]

end CollisionTail
