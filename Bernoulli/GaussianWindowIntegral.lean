module
public import Bernoulli.RhoOriginBound

/-! Integration of the endpoint-window exponential comparison. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail
namespace GaussianModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : GaussianModel T)

noncomputable def oscillation (t : T) (u : ℝ) (m : ℕ) : ℂ :=
  Complex.exp (I * (u : ℂ) * ((stationaryShift M.scales M.family.phase t m).re : ℂ))
noncomputable def characteristic (t : T) (x : ℕ) (u : ℝ) : ℂ :=
  ∫ m, M.oscillation t u m ∂M.law t x
noncomputable def gaussianOscillation (t : T) (u : ℝ) (m : ℕ) : ℂ :=
  Complex.exp (I * (u : ℂ) * ((stationaryShift M.scales M.family.phase t m).re : ℂ) + ((u ^ 2 / 2 : ℝ) : ℂ))

 theorem oscillation_norm (t : T) (u : ℝ) (m : ℕ) : ‖M.oscillation t u m‖ = 1 := by
  rw [oscillation, Complex.norm_exp, imaginary_linear_re, Real.exp_zero]
 theorem gaussianOscillation_norm (t : T) (u : ℝ) (m : ℕ) :
    ‖M.gaussianOscillation t u m‖ = Real.exp (u ^ 2 / 2) := by
  rw [gaussianOscillation, Complex.norm_exp, Complex.add_re, imaginary_linear_re, Complex.ofReal_re, zero_add]
 theorem oscillation_integrable (t : T) (x : ℕ) (u : ℝ) : Integrable (M.oscillation t u) (M.law t x) := by
  have := M.probability t x
  exact (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun m => (M.oscillation_norm t u m).le)
 theorem gaussianOscillation_integrable (t : T) (x : ℕ) (u : ℝ) : Integrable (M.gaussianOscillation t u) (M.law t x) := by
  have := M.probability t x
  exact (integrable_const (Real.exp (u ^ 2 / 2))).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun m => (M.gaussianOscillation_norm t u m).le)
 theorem gaussianOscillation_integral (t : T) (x : ℕ) (u : ℝ) :
    (∫ m, M.gaussianOscillation t u m ∂M.law t x) = ((Real.exp (u ^ 2 / 2) : ℝ) : ℂ) * M.characteristic t x u := by
  simp only [gaussianOscillation, Complex.exp_add, ← Complex.ofReal_exp, oscillation, characteristic]
  rw [integral_mul_const]
  ring

 theorem window_comparison_integral (x : ℕ) :
    ∃ H A C : ℝ, 0 < H ∧ 0 < A ∧ 0 < C ∧ ∀ᶠ t in atTop,
      ∀ R : ℝ, 1 ≤ R → R / M.scales.sigma t < M.scales.spatial.bounds.Rtwo →
      H * R ^ 3 / M.scales.sigma t + R ^ 2 / 2 * A * Real.sqrt (M.scales.gamma t) ≤ 1 →
      ∀ u : ℝ, |u| ≤ R →
      (∫ m in {m | M.scales.inWindow t m},
        ‖M.weight t (imaginarySpectral u (M.scales.sigma t)) m - M.gaussianOscillation t u m‖ ∂M.law t x) ≤
        C * Real.exp (R ^ 2 / 2 + 1) * R ^ 3 * Real.sqrt (M.scales.gamma t) := by
  obtain ⟨H, hH, hTaylor⟩ := M.properties.quadratic_remainder_eventually M.family M.phase_zero
  obtain ⟨_, _, _, _, A, _, _, _, _, hA, _, _, _, hcurv⟩ := M.properties.uniform_estimates
  obtain ⟨E, hE, hErr⟩ := M.shift_error_moment x
  let L := M.scales.spatial.bounds.L
  have hL : 0 < L := M.scales.spatial.bounds.L_pos
  refine ⟨H, A, H + E + A + L⁻¹, hH, hA, by positivity, ?_⟩
  filter_upwards [hTaylor, hcurv, hErr, M.scales.sigma_pos_eventually M.mean_tendsto,
    M.scales.sigma_inv_le_sqrt_gamma_eventually M.mean_tendsto] with t hTaylor hcurv hErr hσ hσγ
  intro R hR hRsmall hsmall u hu
  have := M.probability t x
  let ε := Real.sqrt (M.scales.gamma t)
  let W := {m : ℕ | M.scales.inWindow t m}
  have hW : MeasurableSet W := (Set.to_countable W).measurableSet
  have hR₀ : 0 ≤ R := by linarith
  have hu₂ : u ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hu₃ : |u| ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu 3
  have hwsmall : ‖imaginarySpectral u (M.scales.sigma t)‖ < M.scales.spatial.bounds.Rtwo := by
    rw [imaginarySpectral_norm u _ hσ]
    exact (div_le_div_of_nonneg_right hu hσ.le).trans_lt hRsmall
  have hw : ‖imaginarySpectral u (M.scales.sigma t)‖ < M.scales.spatial.bounds.Rminus := by
    have hh := M.scales.spatial.bounds.Rminus_pos
    dsimp [Bounds.Rtwo] at hwsmall
    linarith
  let P := Real.exp (R ^ 2 / 2 + 1)
  let a := H * R ^ 3 / M.scales.sigma t
  let b := R ^ 2 / 2 * A * ε
  let k := R / (M.scales.sigma t * L) * Real.exp (R ^ 2 / 2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b, ε]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hP : 0 < P := Real.exp_pos _
  have hpoint (m : ℕ) (hm : m ∈ W) :
      ‖M.weight t (imaginarySpectral u (M.scales.sigma t)) m - M.gaussianOscillation t u m‖ ≤
        P * (a + R * M.shiftError t m + b) + k := by
    have ht := hTaylor m hm _ hwsmall
    rw [imaginarySpectral_norm u _ hσ] at ht
    have ht₁ : ‖M.family.phase t m (imaginarySpectral u (M.scales.sigma t)) -
        (M.scales.slope t m : ℂ) * imaginarySpectral u (M.scales.sigma t) -
        (M.scales.curvature t m : ℂ) * imaginarySpectral u (M.scales.sigma t) ^ 2 / 2‖ ≤ a := by
      have he : H * M.scales.sigma t ^ 2 * (|u| / M.scales.sigma t) ^ 3 = H * |u| ^ 3 / M.scales.sigma t := by field_simp
      rw [he] at ht
      exact ht.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu₃ hH.le) hσ.le)
    have hc := hcurv m hm 0 (mem_ball_self M.scales.spatial.bounds.Rtwo_pos)
    rw [M.family.second_origin] at hc
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_zero, add_zero] at hc
    have hc₁ : |M.scales.curvature t m / M.scales.sigma t ^ 2 - 1| ≤ A * ε := by
      have he : M.scales.curvature t m / M.scales.sigma t ^ 2 - 1 =
          (M.scales.curvature t m - M.scales.sigma t ^ 2) / M.scales.sigma t ^ 2 := by field_simp
      rw [he, abs_div, abs_of_pos (sq_pos_of_pos hσ)]
      exact (div_le_iff₀ (sq_pos_of_pos hσ)).mpr hc
    have hc₀ : 0 ≤ A * ε := mul_nonneg hA.le (Real.sqrt_nonneg _)
    have hh := M.window_weight_comparison t m u a (M.shiftError t m) (A * ε) hσ hc₀ hw ht₁
      (by dsimp [shiftError]; rw [abs_sub_comm]) hc₁
    have hquad : u ^ 2 / 2 * (A * ε) ≤ b := by
      have hhalf := div_le_div_of_nonneg_right hu₂ (show (0 : ℝ) ≤ 2 by norm_num)
      exact (mul_le_mul_of_nonneg_right hhalf hc₀).trans_eq (by dsimp only [b]; ring)
    have hex : Real.exp (u ^ 2 / 2 + a + u ^ 2 / 2 * (A * ε)) ≤ P := by
      apply Real.exp_le_exp.mpr
      have hsmall' : a + b ≤ 1 := hsmall
      have hhalf := div_le_div_of_nonneg_right hu₂ (show (0 : ℝ) ≤ 2 by norm_num)
      change u ^ 2 / 2 + a + u ^ 2 / 2 * (A * ε) ≤ R ^ 2 / 2 + 1
      linarith only [hsmall', hhalf, hquad]
    have hbr : a + |u| * M.shiftError t m + u ^ 2 / 2 * (A * ε) ≤ a + R * M.shiftError t m + b := by
      have he := mul_le_mul_of_nonneg_right hu
        (show 0 ≤ M.shiftError t m by dsimp only [shiftError]; exact abs_nonneg _)
      exact add_le_add (add_le_add (le_refl a) he) hquad
    have hrate : |u| / (M.scales.sigma t * M.scales.spatial.rate m) ≤ R / (M.scales.sigma t * L) := by
      apply (div_le_div_of_nonneg_right hu (mul_pos hσ (M.scales.spatial.rate_pos m)).le).trans
      exact div_le_div_of_nonneg_left hR₀ (mul_pos hσ hL)
        (mul_le_mul_of_nonneg_left (M.scales.spatial.rate_lower m).le hσ.le)
    exact hh.trans (add_le_add
      (mul_le_mul hex hbr (by dsimp [shiftError]; positivity) hP.le)
      (mul_le_mul hrate (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)))
  let F (m : ℕ) := P * (a + R * W.indicator (M.shiftError t) m + b) + k
  have hiE : Integrable (W.indicator (M.shiftError t)) (M.law t x) :=
    (integrable_indicator_iff hW).mpr hErr.1
  have hiF : Integrable F (M.law t x) := by
    convert! ((((integrable_const a).add (hiE.const_mul R)).add (integrable_const b)).const_mul P).add
      (integrable_const k) using 1
  have hbound (m : ℕ) : W.indicator (fun m => ‖M.weight t (imaginarySpectral u (M.scales.sigma t)) m - M.gaussianOscillation t u m‖) m ≤ F m := by
    by_cases hm : m ∈ W
    · simpa only [F, Set.indicator_of_mem hm] using hpoint m hm
    · simp only [F, Set.indicator_of_notMem hm, mul_zero, add_zero]
      positivity
  have hiDiff : Integrable (fun m => M.weight t (imaginarySpectral u (M.scales.sigma t)) m - M.gaussianOscillation t u m) (M.law t x) := by
    convert! (M.weight_integrable t x _ hw).sub (M.gaussianOscillation_integrable t x u) using 1
  have hint := integral_mono (hiDiff.norm.indicator hW) hiF hbound
  rw [integral_indicator hW] at hint
  apply hint.trans
  have hiRE : Integrable (fun m => R * W.indicator (M.shiftError t) m) (M.law t x) := hiE.const_mul R
  have hiG : Integrable (fun m => a + R * W.indicator (M.shiftError t) m) (M.law t x) := by
    convert! (integrable_const a).add hiRE using 1
  have hiGb : Integrable (fun m => a + R * W.indicator (M.shiftError t) m + b) (M.law t x) := by
    convert! hiG.add (integrable_const b) using 1
  have hEval : (∫ m, F m ∂M.law t x) = P * (a + R * (∫ m in W, M.shiftError t m ∂M.law t x) + b) + k := by
    dsimp only [F]
    rw [integral_add (hiGb.const_mul P) (integrable_const k), integral_const_mul,
      integral_add hiG (integrable_const b), integral_add (integrable_const a) hiRE,
      integral_const_mul, integral_indicator hW]
    simp
  rw [hEval]
  have hEbound : (∫ m in W, M.shiftError t m ∂M.law t x) ≤ E * ε := hErr.2
  have hi1 : a ≤ H * R ^ 3 * ε := by
    have hh := mul_le_mul_of_nonneg_left hσγ (show 0 ≤ H * R ^ 3 by positivity)
    simpa only [a, div_eq_mul_inv] using hh
  have hExp : Real.exp (R ^ 2 / 2) ≤ P := Real.exp_le_exp.mpr (by linarith)
  have hk₁ : k ≤ P * (L⁻¹ * R * ε) := by
    have hcoef := mul_le_mul_of_nonneg_left hσγ (show 0 ≤ R * L⁻¹ by positivity)
    have he : R / (M.scales.sigma t * L) = R * L⁻¹ * (M.scales.sigma t)⁻¹ := by ring
    dsimp [k]
    rw [he]
    have hh := mul_le_mul hcoef hExp (Real.exp_pos _).le (by positivity)
    convert hh using 1; ring
  have hR₂ : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by omega)
  have hR₃ : R ≤ R ^ 3 := le_self_pow₀ hR (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left hEbound (show 0 ≤ P * R by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hi1 hP.le
  have h₃ := mul_le_mul_of_nonneg_left hR₂ (show 0 ≤ P * A * ε by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hR₃ (show 0 ≤ P * E * ε by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hR₃ (show 0 ≤ P * L⁻¹ * ε by positivity)
  change P * (a + R * (∫ m in W, M.shiftError t m ∂M.law t x) + b) + k ≤
    (H + E + A + L⁻¹) * P * R ^ 3 * ε
  dsimp only [b] at *
  nlinarith only [h₁, h₂, h₃, h₄, h₅, hk₁, hP, ha, hb]

end GaussianModel
end CollisionTail
