module
public import Bernoulli.ExactSaddleLocalLimit

/-! Gaussian replacement of the exact saddle height and curvature. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail
namespace DecouplingModel
variable {T : Type} [SemilatticeSup T] [Nonempty T] (M : DecouplingModel T)

theorem leading_formula (t : T) (m : ℕ) (hb : 0 < saddleCurvature (M.phase t m)) :
    M.leading t m = ((1 / (M.scales.spatial.rate m * Real.sqrt (2 * Real.pi)) : ℝ) : ℂ) *
      (saddleCurvature (M.phase t m) ^ (-(1 / 2 : ℝ)) : ℝ) *
        Complex.exp (M.phase t m (saddle (M.phase t m) : ℂ)) := by
  rw [leading, Saddle.gaussianLocalMoment_zero _ _ _ _ _ hb]
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hrate := M.scales.spatial.rate_pos m
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
  have hc : Real.sqrt (2 * Real.pi) / (M.scales.spatial.rate m * 2 * Real.pi) =
      1 / (M.scales.spatial.rate m * Real.sqrt (2 * Real.pi)) := by
    field_simp
    nlinarith only [hsq]
  calc
    _ = ((Real.sqrt (2 * Real.pi) / (M.scales.spatial.rate m * 2 * Real.pi) : ℝ) : ℂ) *
        (saddleCurvature (M.phase t m) ^ (-(1 / 2 : ℝ)) : ℝ) *
          Complex.exp (M.phase t m (saddle (M.phase t m) : ℂ)) := by push_cast; ring
    _ = _ := by rw [hc]

theorem leading_gaussian_error (R : CurvatureReplacementProperties M.scales M.phase)
    (CE : ℝ) (hCE : 0 < CE)
    (hexp : ∀ᶠ t in atTop, ∀ m, M.scales.inWindow t m →
      ‖Complex.exp (M.phase t m (saddle (M.phase t m) : ℂ)) -
        (Real.exp (-(M.scales.sigma t * saddle (M.phase t m)) ^ 2 / 2) : ℝ)‖ ≤
        CE * Real.sqrt (M.scales.gamma t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ m, M.scales.inWindow t m →
      ‖M.leading t m -
        ((1 / (M.scales.spatial.rate m * Real.sqrt (2 * Real.pi) * M.scales.sigma t) : ℝ) : ℂ) *
          (Real.exp (-(M.scales.sigma t * saddle (M.phase t m)) ^ 2 / 2) : ℝ)‖ ≤
        C * Real.sqrt (M.scales.gamma t) / M.scales.sigma t := by
  obtain ⟨A, hA, hcurv⟩ := R
  obtain ⟨_, _, _, _, _, _, _, hcert⟩ := M.saddle_properties
  let D := (2 : ℝ) ^ (1 / 2 : ℝ)
  let Lp := Saddle.powerLipschitzConstant (-(1 / 2 : ℝ))
  let C := (D * CE + Lp * A) / (M.scales.spatial.bounds.L * Real.sqrt (2 * Real.pi)) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hLp : 0 ≤ Lp := by dsimp [Lp, Saddle.powerLipschitzConstant]; positivity
  refine ⟨C, by dsimp [C]; have := M.scales.spatial.bounds.L_pos; positivity, ?_⟩
  filter_upwards [hcurv, hexp, hcert, M.scales.sigma_pos_eventually M.mean_tendsto] with t hcurv hexp hcert hσ m hmwin
  let b := saddleCurvature (M.phase t m)
  let v := M.scales.sigma t * saddle (M.phase t m)
  let ε := Real.sqrt (M.scales.gamma t)
  let q := 1 / (M.scales.spatial.rate m * Real.sqrt (2 * Real.pi))
  have U := hcert m hmwin
  have hb : 0 < b := U.curvature_pos
  have hratio : b / M.scales.sigma t ^ 2 ∈ Icc (1 / 2 : ℝ) 2 := by
    constructor
    · exact (le_div_iff₀ (sq_pos_of_pos hσ)).mpr (by nlinarith [U.curvature_lower])
    · exact (div_le_iff₀ (sq_pos_of_pos hσ)).mpr U.curvature_upper
  have hc := Saddle.curvature_power_error b (M.scales.sigma t) (-(1 / 2 : ℝ)) (A * ε) hσ
    (by norm_num) hratio (hcurv m hmwin)
  norm_num only [mul_neg, mul_one, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_neg_one] at hc
  have hpow := Saddle.curvature_power_le b (M.scales.sigma t) (-(1 / 2 : ℝ)) hσ U.curvature_lower (by norm_num)
  norm_num only [neg_neg, mul_neg, mul_one, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_neg_one] at hpow
  have hq : 0 < q := by dsimp [q]; exact one_div_pos.mpr (mul_pos (M.scales.spatial.rate_pos m) (by positivity))
  have hqB : q ≤ 1 / (M.scales.spatial.bounds.L * Real.sqrt (2 * Real.pi)) := by
    apply one_div_le_one_div_of_le (by have := M.scales.spatial.bounds.L_pos; positivity)
    exact mul_le_mul_of_nonneg_right (M.scales.spatial.rate_lower m).le (Real.sqrt_nonneg _)
  have hG : Real.exp (-v ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
  have hid : M.leading t m -
      ((1 / (M.scales.spatial.rate m * Real.sqrt (2 * Real.pi) * M.scales.sigma t) : ℝ) : ℂ) *
        (Real.exp (-v ^ 2 / 2) : ℝ) =
      (q : ℂ) * ((b ^ (-(1 / 2 : ℝ)) : ℝ) *
          (Complex.exp (M.phase t m (saddle (M.phase t m) : ℂ)) - (Real.exp (-v ^ 2 / 2) : ℝ)) +
        (((b ^ (-(1 / 2 : ℝ)) - (M.scales.sigma t)⁻¹ : ℝ) : ℂ) * (Real.exp (-v ^ 2 / 2) : ℝ))) := by
    rw [M.leading_formula t m hb]
    dsimp [q, b]
    push_cast
    ring
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  have he := norm_add_le
    (((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (Complex.exp (M.phase t m (saddle (M.phase t m) : ℂ)) - (Real.exp (-v ^ 2 / 2) : ℝ)))
    (((b ^ (-(1 / 2 : ℝ)) - (M.scales.sigma t)⁻¹ : ℝ) : ℂ) * (Real.exp (-v ^ 2 / 2) : ℝ))
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hb _), Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at he
  have h₁ := mul_le_mul hpow (hexp m hmwin) (norm_nonneg _) (by positivity : 0 ≤ D * (M.scales.sigma t)⁻¹)
  have h₂ := mul_le_mul hc hG (Real.exp_pos _).le (show 0 ≤ Lp * (A * ε) * (M.scales.sigma t)⁻¹ by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (he.trans (add_le_add h₁ h₂)) hq.le
  have h₄ := mul_le_mul_of_nonneg_right hqB
    (show 0 ≤ (D * CE + Lp * A) * ε * (M.scales.sigma t)⁻¹ by positivity)
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  dsimp [C]
  dsimp only [D, Lp, ε] at h₃ h₄ hε ⊢
  simp only [div_eq_mul_inv] at h₃ h₄ ⊢
  nlinarith only [h₃, h₄, mul_nonneg hε (inv_nonneg.mpr hσ.le)]

/-- Equation (144), before identifying the local saddle with the paper's
    meromorphic minimum-modulus selection. -/
theorem local_limit (x : ℕ) (R : CurvatureReplacementProperties M.scales M.phase)
    (CE : ℝ) (hCE : 0 < CE)
    (hexp : ∀ᶠ t in atTop, ∀ m, M.scales.inWindow t m →
      Real.exp (M.phase t m (saddle (M.phase t m) : ℂ)).re ≤ 1 ∧
      ‖Complex.exp (M.phase t m (saddle (M.phase t m) : ℂ)) -
        (Real.exp (-(M.scales.sigma t * saddle (M.phase t m)) ^ 2 / 2) : ℝ)‖ ≤
        CE * Real.sqrt (M.scales.gamma t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ m, M.scales.inWindow t m →
      ‖(M.probability t x m : ℂ) -
        rho M.scales.spatial.rate x (saddle (M.phase t m) : ℂ) /
          ((M.scales.spatial.rate m * Real.sqrt (2 * Real.pi) * M.scales.sigma t : ℝ) : ℂ) *
          (Real.exp (-(M.scales.sigma t * saddle (M.phase t m)) ^ 2 / 2) : ℝ)‖ ≤
        C * Real.sqrt (M.scales.gamma t) / M.scales.sigma t := by
  obtain ⟨CX, hCX, hX⟩ := M.exact_saddle_error x (hexp.mono fun _ ht m hm => (ht m hm).1)
  obtain ⟨CG, hCG, hG⟩ := M.leading_gaussian_error R CE hCE (hexp.mono fun _ ht m hm => (ht m hm).2)
  obtain ⟨_, _, _, _, _, _, _, hcert⟩ := M.saddle_properties
  let P := (1 + M.scales.spatial.bounds.Rtwo / M.scales.spatial.bounds.L) ^ x
  have hP : 0 ≤ P := by dsimp [P]; have := M.scales.spatial.bounds.Rtwo_pos; have := M.scales.spatial.bounds.L_pos; positivity
  let C := CX + P * CG + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hX, hG, hcert, M.scales.sigma_inv_le_sqrt_gamma_eventually M.mean_tendsto,
    M.scales.sigma_pos_eventually M.mean_tendsto] with t hX hG hcert hinv hσ m hmwin
  let u := saddle (M.phase t m)
  let G := ((1 / (M.scales.spatial.rate m * Real.sqrt (2 * Real.pi) * M.scales.sigma t) : ℝ) : ℂ) *
    (Real.exp (-(M.scales.sigma t * u) ^ 2 / 2) : ℝ)
  have hmono := hcert m hmwin
  have hrho : ‖rho M.scales.spatial.rate x (u : ℂ)‖ ≤ P :=
    Saddle.rho_norm_le _ _ _ M.scales.spatial.bounds.L_pos
      (fun k => (M.scales.spatial.rate_lower k).le) x _ (by
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith [hmono.small, abs_nonneg u])
  have hid : rho M.scales.spatial.rate x (u : ℂ) /
      ((M.scales.spatial.rate m * Real.sqrt (2 * Real.pi) * M.scales.sigma t : ℝ) : ℂ) *
      (Real.exp (-(M.scales.sigma t * u) ^ 2 / 2) : ℝ) = rho M.scales.spatial.rate x (u : ℂ) * G := by
    dsimp [G]
    push_cast
    ring
  change ‖(M.probability t x m : ℂ) - rho M.scales.spatial.rate x (u : ℂ) / _ * _‖ ≤ _
  rw [hid]
  have hh := norm_sub_le_norm_sub_add_norm_sub (M.probability t x m : ℂ)
    (rho M.scales.spatial.rate x (u : ℂ) * M.leading t m) (rho M.scales.spatial.rate x (u : ℂ) * G)
  rw [← mul_sub, norm_mul] at hh
  have h₁ : ‖rho M.scales.spatial.rate x (u : ℂ)‖ * ‖M.leading t m - G‖ ≤
      P * (CG * Real.sqrt (M.scales.gamma t) / M.scales.sigma t) :=
    mul_le_mul hrho (hG m hmwin) (norm_nonneg _) hP
  have h₂ := mul_le_mul_of_nonneg_left hinv (show 0 ≤ CX * (M.scales.sigma t)⁻¹ by positivity)
  have h₃ : ‖(M.probability t x m : ℂ) - rho M.scales.spatial.rate x (u : ℂ) * M.leading t m‖ ≤
      CX / M.scales.sigma t ^ 2 := hX m hmwin
  simp only [div_eq_mul_inv, ← inv_pow] at h₁ h₃ ⊢
  dsimp [C]
  nlinarith only [hh, h₁, h₂, h₃, mul_nonneg (Real.sqrt_nonneg (M.scales.gamma t)) (inv_nonneg.mpr hσ.le)]

end DecouplingModel
end CollisionTail
