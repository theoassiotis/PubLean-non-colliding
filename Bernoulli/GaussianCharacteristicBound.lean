module
public import Bernoulli.GaussianExceptionalProbability

/-! Uniform scalar characteristic-function bounds, with explicit growing
frequency conditions and explicit dependence on the frequency radius. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail
namespace GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

 theorem characteristic_norm_le_one (t : T) (x : ℕ) (u : ℝ) : ‖M.characteristic t x u‖ ≤ 1 := by
  have := M.probability t x
  apply (norm_integral_le_integral_norm _).trans
  simp only [M.oscillation_norm, integral_const, probReal_univ, smul_eq_mul, mul_one]
  exact le_rfl

/-- The constraints are deterministic and permit a growing frequency radius.
No threshold depending on a fixed radius is substituted into a varying-radius
argument. -/
 theorem characteristic_bound (x : ℕ) :
    ∃ H A d C Z Q B : ℝ, 0 < H ∧ 0 < A ∧ 0 < d ∧ 0 < C ∧ 0 < Z ∧ 0 < Q ∧ 0 < B ∧
      ∀ᶠ t in atTop, ∀ R : ℝ, 1 ≤ R →
        R / M.scales.sigma t ≤ 1 → R / M.scales.sigma t < M.scales.spatial.bounds.Rtwo →
        2 * R ^ 2 ≤ M.scales.spatial.bounds.momentRadius * M.scales.spatial.bounds.L * Real.sqrt d * M.scales.sigma t →
        H * R ^ 3 / M.scales.sigma t + R ^ 2 / 2 * A * Real.sqrt (M.scales.gamma t) ≤ 1 →
        ∀ u : ℝ, |u| ≤ R →
        ‖M.characteristic t x u - ((Real.exp (-u ^ 2 / 2) : ℝ) : ℂ)‖ ≤
          (C * Real.exp (R ^ 2 / 2 + 1) * R ^ 3 + Z * Real.exp (Q * R ^ 2) +
            B * (1 + Real.exp (R ^ 2 / 2)) + rhoErrorConstant M.scales.spatial.bounds.L x * R) *
              Real.sqrt (M.scales.gamma t) := by
  obtain ⟨H, A, C, hH, hA, hC, hGood⟩ := M.window_comparison_integral x
  obtain ⟨d, D, Z, hd, hD, hZ, hSquare⟩ := M.weight_square_moment x
  obtain ⟨B, hB, hBad⟩ := M.exceptional_probability x
  let Q := (M.moment.B / M.scales.spatial.bounds.L + D) / d
  have hQ : 0 < Q := div_pos (add_pos_of_pos_of_nonneg (div_pos M.moment.B_pos M.scales.spatial.bounds.L_pos) hD) hd
  refine ⟨H, A, d, C, Z, Q, B, hH, hA, hd, hC, hZ, hQ, hB, ?_⟩
  filter_upwards [hGood, hSquare, hBad, M.scales.gamma_pos_eventually M.mean_tendsto,
    M.scales.gamma_lt_one_eventually M.mean_tendsto, M.scales.sigma_pos_eventually M.mean_tendsto,
    M.scales.sigma_inv_le_sqrt_gamma_eventually M.mean_tendsto]
    with t hGood hSquare hBad hγ hγ₁ hσ hσγ
  intro R hR hR₁ hRsmall hfreq hsmall u hu
  have := M.probability t x
  let ε := Real.sqrt (M.scales.gamma t)
  let W := {m : ℕ | M.scales.inWindow t m}
  let w := imaginarySpectral u (M.scales.sigma t)
  have hε : 0 < ε := Real.sqrt_pos.mpr hγ
  have hε₁ : ε ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hγ₁.le
  have hu₂ : u ^ 2 ≤ R ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hwu : ‖w‖ ≤ R / M.scales.sigma t := by
    rw [imaginarySpectral_norm u _ hσ]
    exact div_le_div_of_nonneg_right hu hσ.le
  have hwsmall : ‖w‖ < M.scales.spatial.bounds.Rminus := by
    have hh := hwu.trans_lt hRsmall
    have hR := M.scales.spatial.bounds.Rminus_pos
    dsimp [Bounds.Rtwo] at hh
    linarith
  have hs := hSquare u ((mul_le_mul_of_nonneg_left hu₂ (by norm_num)).trans hfreq)
  have hsB : (∫ m, ‖M.weight t w m‖ ^ 2 ∂M.law t x) ≤ Z * Real.exp (Q * R ^ 2) := by
    apply hs.2.trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu₂ hQ.le)) hZ.le
  have hYn (m : ℕ) : ‖M.gaussianOscillation t u m‖ ≤ Real.exp (R ^ 2 / 2) := by
    rw [M.gaussianOscillation_norm]
    exact Real.exp_le_exp.mpr (by linarith)
  have hBp : (M.law t x).real Wᶜ ≤ B * ε ^ 2 := by
    rw [Real.sq_sqrt hγ.le]
    exact hBad
  have hI := characteristic_integral_comparison (M.law t x) (M.weight t w) (M.gaussianOscillation t u) W
    ε B (Z * Real.exp (Q * R ^ 2)) (Real.exp (R ^ 2 / 2))
    (C * Real.exp (R ^ 2 / 2 + 1) * R ^ 3 * ε) hε hε₁ (Real.exp_pos _).le
    (M.weight_integrable t x w hwsmall) (M.gaussianOscillation_integrable t x u) hs.1 hsB hYn hBp
    (hGood R hR hRsmall hsmall u hu)
  rw [M.weight_expectation t x w hwsmall, M.gaussianOscillation_integral] at hI
  have hρ : ‖rho M.scales.spatial.rate x w - 1‖ ≤
      rhoErrorConstant M.scales.spatial.bounds.L x * R * ε := by
    have hh := rho_sub_one_bound M.scales.spatial x w (hwu.trans hR₁)
    have hK := rhoErrorConstant_nonneg M.scales.spatial.bounds.L M.scales.spatial.bounds.L_pos x
    have h₁ := mul_le_mul_of_nonneg_left hwu hK
    have h₂ := mul_le_mul_of_nonneg_left hσγ (show 0 ≤ rhoErrorConstant M.scales.spatial.bounds.L x * R by
      exact mul_nonneg hK (by linarith))
    apply hh.trans (h₁.trans _)
    simpa only [div_eq_mul_inv, mul_assoc] using h₂
  have hh := gaussian_characteristic_normalize (M.characteristic t x u) (rho M.scales.spatial.rate x w) u _ _ hI hρ
  apply hh.trans_eq
  dsimp [ε]
  ring

end GaussianModel
end CollisionTail
