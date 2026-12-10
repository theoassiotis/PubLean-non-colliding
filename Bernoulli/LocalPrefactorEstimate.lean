module
public import Bernoulli.PhaseHeightComparison

/-! A Lipschitz prefactor costs one additional inverse curvature power. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Complex Metric Set Filter MeasureTheory Inhomogeneous
open scoped Topology NNReal
namespace CollisionTail

noncomputable def rhoLipschitzConstant (L R : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => rhoLipschitzConstant L R n * (1 + R / L) + (1 + R / L) ^ n / L

theorem rhoLipschitzConstant_nonneg (L R : ℝ) (hL : 0 < L) (hR : 0 ≤ R) (x : ℕ) :
    0 ≤ rhoLipschitzConstant L R x := by
  induction x with
  | zero => rfl
  | succ n ih => simp only [rhoLipschitzConstant]; positivity

/-- A Lipschitz bound uniform over all environments with the same lower rate. -/
theorem rho_lipschitz_bound (rate : ℕ → ℝ) (L R : ℝ) (hL : 0 < L) (hR : 0 ≤ R)
    (hr : ∀ k, L ≤ rate k) (x : ℕ) (z w : ℂ) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖rho rate x z - rho rate x w‖ ≤ rhoLipschitzConstant L R x * ‖z - w‖ := by
  induction x with
  | zero => simp [rho, rhoLipschitzConstant]
  | succ n ih =>
    have hrn : 0 < rate n := hL.trans_le (hr n)
    have haz : ‖1 - z / (rate n : ℂ)‖ ≤ 1 + R / L := by
      have hh := norm_sub_le (1 : ℂ) (z / (rate n : ℂ))
      rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrn] at hh
      have hd := (div_le_div_of_nonneg_right hz hrn.le).trans
        (div_le_div_of_nonneg_left hR hL (hr n))
      exact hh.trans (by linarith)
    have had : ‖(1 - z / (rate n : ℂ)) - (1 - w / (rate n : ℂ))‖ ≤ ‖z - w‖ / L := by
      rw [show (1 - z / (rate n : ℂ)) - (1 - w / (rate n : ℂ)) = -(z - w) / (rate n : ℂ) by ring,
        norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrn]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hL (hr n)
    have hp := Saddle.rho_norm_le rate L R hL hr n w hw
    rw [rho_succ, rho_succ]
    have hid : rho rate n z * (1 - z / (rate n : ℂ)) - rho rate n w * (1 - w / (rate n : ℂ)) =
        (rho rate n z - rho rate n w) * (1 - z / (rate n : ℂ)) +
          rho rate n w * ((1 - z / (rate n : ℂ)) - (1 - w / (rate n : ℂ))) := by ring
    rw [hid]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    have h₁ := mul_le_mul ih haz (norm_nonneg _) (by have := rhoLipschitzConstant_nonneg L R hL hR n; positivity)
    have h₂ := mul_le_mul hp had (norm_nonneg _) (by positivity : 0 ≤ (1 + R / L) ^ n)
    dsimp [rhoLipschitzConstant]
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    nlinarith only [h₁, h₂]

end CollisionTail
namespace Saddle

theorem localIntegral_factor (rate : ℕ → ℝ) (m : ℕ) (f : ℂ → ℂ)
    (u δ : ℝ) (p : ℂ → ℂ) :
    localIntegral rate m f u δ p =
      (Complex.exp (f (u : ℂ)) / ((rate m : ℂ) * 2 * Real.pi * I)) *
        ∫ x in -δ..δ, p (LocalDescent.curve f u x) * LocalDescent.velocity f u x *
          Complex.exp (f (LocalDescent.curve f u x) - f (u : ℂ)) := by
  unfold localIntegral
  have he (x : ℝ) : Complex.exp (f (LocalDescent.curve f u x)) =
      Complex.exp (f (u : ℂ)) * Complex.exp (f (LocalDescent.curve f u x) - f (u : ℂ)) := by
    rw [← Complex.exp_add, add_sub_cancel]
  simp_rw [he]
  have hi : (fun x => p (LocalDescent.curve f u x) * LocalDescent.velocity f u x *
      (Complex.exp (f (u : ℂ)) * Complex.exp (f (LocalDescent.curve f u x) - f (u : ℂ)))) =
      fun x => Complex.exp (f (u : ℂ)) * (p (LocalDescent.curve f u x) *
        LocalDescent.velocity f u x * Complex.exp (f (LocalDescent.curve f u x) - f (u : ℂ))) := by
    funext x; ring
  rw [hi, intervalIntegral.integral_const_mul]
  ring

theorem localIntegral_prefactor_error (rate : ℕ → ℝ) (m : ℕ) (f p : ℂ → ℂ)
    (u δ b J K : ℝ) (hδ : 0 ≤ δ) (hb : 0 < b) (hr : 0 < rate m)
    (hJ : 0 ≤ J) (hK : 0 ≤ K) (hp : Continuous p)
    (hc : ContinuousOn (fun x => f (LocalDescent.curve f u x)) (uIcc (-δ) δ))
    (hLip : ∀ x ∈ Icc (-δ) δ, ‖p (LocalDescent.curve f u x) - p (u : ℂ)‖ ≤ J * |x|)
    (hvel : ∀ x ∈ Icc (-δ) δ, ‖LocalDescent.velocity f u x‖ ≤ K)
    (hexp : ∀ x ∈ Icc (-δ) δ,
      ‖Complex.exp (f (LocalDescent.curve f u x) - f (u : ℂ))‖ ≤ Real.exp (-b * x ^ 2 / 4)) :
    ‖localIntegral rate m f u δ p - p (u : ℂ) * localMoment rate m f u δ 0‖ ≤
      Real.exp (f (u : ℂ)).re / (rate m * 2 * Real.pi) *
        (J * K * absMoment 1 (1 / 4)) * b⁻¹ := by
  let G := fun x => LocalDescent.velocity f u x * Complex.exp (f (LocalDescent.curve f u x) - f (u : ℂ))
  let P := fun x => p (LocalDescent.curve f u x) * LocalDescent.velocity f u x *
    Complex.exp (f (LocalDescent.curve f u x) - f (u : ℂ))
  have hiG : IntervalIntegrable G volume (-δ) δ := by
    apply ContinuousOn.intervalIntegrable
    exact (velocity_continuous f u).continuousOn.mul (Complex.continuous_exp.comp_continuousOn (hc.sub continuousOn_const))
  have hiP : IntervalIntegrable P volume (-δ) δ := by
    apply ContinuousOn.intervalIntegrable
    exact ((hp.comp (LocalDescent.curve_contDiff f u).continuous).continuousOn.mul
      (velocity_continuous f u).continuousOn).mul (Complex.continuous_exp.comp_continuousOn (hc.sub continuousOn_const))
  let A := Complex.exp (f (u : ℂ)) / ((rate m : ℂ) * 2 * Real.pi * I)
  have hid : localIntegral rate m f u δ p - p (u : ℂ) * localMoment rate m f u δ 0 =
      A * ∫ x in -δ..δ, (p (LocalDescent.curve f u x) - p (u : ℂ)) * G x := by
    rw [localIntegral_factor, localMoment_factor]
    simp only [normalizedMoment, pow_zero, one_mul]
    change A * (∫ x in -δ..δ, P x) - p (u : ℂ) * (A * ∫ x in -δ..δ, G x) = _
    rw [show A * (∫ x in -δ..δ, P x) - p (u : ℂ) * (A * ∫ x in -δ..δ, G x) =
      A * ((∫ x in -δ..δ, P x) - p (u : ℂ) * ∫ x in -δ..δ, G x) by ring,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hiP (hiG.const_mul _)]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [P, G]
    ring
  have hbnd (x : ℝ) (hx : x ∈ Icc (-δ) δ) :
      ‖(p (LocalDescent.curve f u x) - p (u : ℂ)) * G x‖ ≤
        (J * K) * (|x| * Real.exp (-(b / 4) * x ^ 2)) := by
    rw [norm_mul]
    have hG : ‖G x‖ ≤ K * Real.exp (-b * x ^ 2 / 4) := by
      dsimp only [G]
      rw [norm_mul]
      exact mul_le_mul (hvel x hx) (hexp x hx) (norm_nonneg _) hK
    have hh := mul_le_mul (hLip x hx) hG (norm_nonneg _) (mul_nonneg hJ (abs_nonneg x))
    apply hh.trans_eq
    rw [show -b * x ^ 2 / 4 = -(b / 4) * x ^ 2 by ring]
    ring
  have hiB : IntervalIntegrable (fun x : ℝ => (J * K) * (|x| * Real.exp (-(b / 4) * x ^ 2))) volume (-δ) δ := by
    apply Continuous.intervalIntegrable
    fun_prop
  have he := intervalIntegral.norm_integral_le_of_norm_le (show -δ ≤ δ by linarith)
    (Filter.Eventually.of_forall fun x hx => hbnd x ⟨hx.1.le, hx.2⟩) hiB
  have hgauss := gaussian_abs_interval_le 1 (b / 4) δ (by positivity) hδ
  simp only [pow_one] at hgauss
  rw [intervalIntegral.integral_const_mul] at he
  have h₁ := mul_le_mul_of_nonneg_left hgauss (mul_nonneg hJ hK)
  have hscale := absMoment_scaling 1 b (1 / 4) hb (by norm_num)
  norm_num only [Nat.cast_one, one_add_one_eq_two, neg_div, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_neg_one] at hscale
  have hnA : ‖A‖ = Real.exp (f (u : ℂ)).re / (rate m * 2 * Real.pi) := by
    simp only [A, norm_div, Complex.norm_exp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, norm_ofNat, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  rw [hid, norm_mul, hnA]
  have hh := mul_le_mul_of_nonneg_left (he.trans h₁) (by positivity : 0 ≤ Real.exp (f (u : ℂ)).re / (rate m * 2 * Real.pi))
  exact hh.trans_eq (by rw [show b / 4 = b * (1 / 4) by ring, hscale]; ring)

end Saddle
